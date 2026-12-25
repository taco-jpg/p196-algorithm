#!/usr/bin/env python3
"""Source-only hosted transport for the reviewed V18 disk executor.
Only the explicitly selected 'run' mode may invoke that executor's run command.
"""
import base64, hashlib, json, os, pathlib, re, shutil, signal, subprocess, sys, time, urllib.error, urllib.parse, urllib.request
ROOT = pathlib.Path("/home/runner/work/_temp/p196_hosted_v18_production01")
REPO = "taco-jpg/p196-algorithm"
API = "https://api.github.com/repos/" + REPO
SOURCE_DIR = pathlib.Path(__file__).resolve().parent
H = ROOT / "hosted"
MAX_COMPONENT = 8 * 1024 * 1024
CHUNK = 512 * 1024
NODE_VERSION = "v24.24.0"
BOOTSTRAP_SHA = "70f51283c76363c6fefc07f8106d5e88494e7b63ff72613604ab671b738a8163"
ADAPTER_SHA = "a327c388790d8dd07dd18001043b958b30ec58af15b76f0590b4e633abdf2030"
EXECUTOR_SHA = "aaeb7aba7696bf4b7a24ceea18ae4d34e3fa7eef7fe0591348d596fbd4f7bbea"
FACTORY_SHA = "3d697e2c7bf957cc02cd3fec68c6dbee78f65c18671bc7792aaca5a50e228e95"
RUNNER_SHA = "b3f5a37e07d59d4f03e3665b10457a51eb27b20862e51b9b20856f623646873d"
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

def event(status, **fields):
    record = {"schema":"p196-hosted-v18-stage-event-v1", "sequence":len(stage_events)+1,
              "status":status, "utc":time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), **fields}
    save_new(H / "events" / ("%04d.json" % record["sequence"]), canonical(record))
    stage_events.append(record)
    return record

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
        try:
            with urllib.request.urlopen(request, timeout=90) as response:
                return json.loads(response.read())
        except urllib.error.HTTPError as error:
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

def child(name, argv, timeout=900, physical=False):
    global run_commands_started, run_commands_exited
    event("CHILD_STARTING", name=name, physical_run_command=physical, argv=argv)
    environment = {key:os.environ[key] for key in ("PATH", "HOME", "LANG", "LC_ALL", "TZ") if key in os.environ}
    environment["TZ"] = "UTC"
    out_file, err_file = H / (name + ".stdout"), H / (name + ".stderr")
    with open(out_file, "xb", buffering=0) as out, open(err_file, "xb", buffering=0) as err:
        process = subprocess.Popen(argv, cwd=ROOT, stdout=out, stderr=err, env=environment, start_new_session=True)
        session_id = os.getsid(process.pid)
        if physical:
            run_commands_started += 1
        try:
            code = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGTERM)
            try:
                code = process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                code = process.wait()
        os.fsync(out.fileno())
        os.fsync(err.fileno())
    if physical:
        run_commands_exited += 1
    record = {"schema":"p196-hosted-v18-collected-child-exit-v1", "status":"PROCESS_EXIT_COLLECTED",
              "name":name, "physical_run_command":physical, "process_id":process.pid, "session_id":session_id,
              "exit_code":code, "stdout_sha256":file_sha(out_file), "stderr_sha256":file_sha(err_file)}
    save_new(H / (name + ".exit.json"), canonical(record))
    event("CHILD_EXIT_COLLECTED", exit_record=record)
    require(code == 0, "Actual child failure %s exit %s; no retry" % (name, code))
    return out_file

def create_blob(raw):
    digest = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()
    result = api("POST", "/git/blobs", {"encoding":"base64", "content":base64.b64encode(raw).decode("ascii")})
    require(result.get("sha") == digest, "Created exact immutable blob")
    back = api("GET", "/git/blobs/" + digest)
    require(back.get("encoding") == "base64" and base64.b64decode(back["content"]) == raw, "Exact external blob readback")
    return digest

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
    back = api("GET", "/git/ref/" + relative)
    require(back.get("object", {}).get("sha") == commit["sha"], "Exact permanent reference readback")
    return {"ref":ref, "commit":commit["sha"], "path":file_path, "sha256":sha(raw), "blob_sha":blob}

def claim_frontier(invocation, native_intent, authority):
    global remote_claim_attempted
    full = native_intent["input_bindings"]["full"]["json_sha256"]
    require(SHA64.fullmatch(full), "Exact original physical frontier")
    record = {"schema":"p196-hosted-v18-permanent-invocation-claim-v1", "status":"CLAIMED_NEVER_AUTO_RETRY",
              "offset":invocation["offset"], "ordinal":invocation["ordinal"], "physical_full_sha256":full,
              "runner_sha256":RUNNER_SHA, "factory_sha256":FACTORY_SHA, "executor_sha256":EXECUTOR_SHA,
              "external_intent":invocation["native_intent"], "authority":invocation["authority"],
              "github_run_id":int(os.environ["GITHUB_RUN_ID"]), "github_run_attempt":1,
              "source_head":os.environ["GITHUB_SHA"], "node_version":NODE_VERSION,
              "native_last_metadata_save_outcome":"UNKNOWN_PRESERVED",
              "native_and_cloud_execution_forbidden":True, "automatic_retry":False}
    base = "research/checkpoints/13b-hosted-v18-production/claims/"
    frontier = "refs/heads/p196-hosted-v18-frontier-%s-%s" % (invocation["offset"], full)
    ordinal = "refs/heads/p196-hosted-v18-ordinal-%s-%s" % (invocation["authority"]["sha256"], invocation["ordinal"])
    remote_claim_attempted = True
    event("REMOTE_CLAIM_SEQUENCE_STARTING_NO_RUNNER", frontier=frontier, ordinal_ref=ordinal)
    for label, ref in (("frontier", frontier), ("ordinal", ordinal)):
        receipt = create_ref_record(ref, base + label + "-" + full + "-" + str(invocation["ordinal"]) + ".json", record, os.environ["GITHUB_SHA"])
        remote_claims.append(receipt)
        save_new(H / ("REMOTE_" + label.upper() + "_CLAIM.json"), canonical(receipt))
    require(len(remote_claims) == 2, "Both permanent external claims before source evaluation")
    event("REMOTE_CLAIMS_BOUND_NO_RUNNER_YET", claims=remote_claims)

def initial_files():
    records = []
    for file in sorted(ROOT.rglob("*")):
        if file.is_file() and not file.is_symlink() and "component_cache" not in file.relative_to(ROOT).parts:
            records.append({"path":file.relative_to(ROOT).as_posix(), "bytes":file.stat().st_size, "sha256":file_sha(file)})
    save_new(H / "PREEXECUTION_FILE_INDEX.json", canonical(records))

def main(invocation_file, invocation_pin):
    global owned_root
    require(os.environ.get("GITHUB_REPOSITORY") == REPO and os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Only the first Actions job attempt")
    require(SHA40.fullmatch(os.environ.get("GITHUB_SHA", "")), "Exact immutable source head")
    require(not ROOT.exists(), "Fresh isolated hosted root; never overwrite a surviving directory")
    ROOT.mkdir(parents=True, mode=0o700)
    H.mkdir(mode=0o700)
    owned_root = True
    raw = read_bounded(invocation_file, 2 * 1024 * 1024)
    require(sha(raw) == invocation_pin, "Reviewed external invocation file")
    invocation = json.loads(raw)
    require(invocation.get("schema") == "p196-hosted-v18-invocation-v1" and invocation.get("status") == "FROZEN_REVIEWED_FOR_ONE_JOB", "Unbound templates cannot run")
    require(invocation.get("mode") in ("prepare", "run") and invocation.get("offset") in (0, 2) and
            isinstance(invocation.get("ordinal"), int) and invocation["ordinal"] >= 1, "Exact mode, offset and ordinal")
    require(invocation.get("runner_sha256") == RUNNER_SHA and invocation.get("factory_sha256") == FACTORY_SHA and
            invocation.get("executor_sha256") == EXECUTOR_SHA and invocation.get("adapter_sha256") == ADAPTER_SHA, "Unchanged reviewed physical sources")
    save_new(H / "INVOCATION.json", raw)
    require(subprocess.check_output(["node", "--version"], text=True).strip() == NODE_VERSION, "Pinned qualified Node runtime")
    event("DATA_ONLY_PREPARATION_STARTED", mode=invocation["mode"], resources=resources())
    for filename, expected in invocation["transport_source_hashes"].items():
        require(filename in ("hosted_batch.py", "hydrate.cjs", "v18_production_batch_once.cjs", "native_adapter_sequential_keys.cjs") and
                SHA64.fullmatch(expected) and file_sha(SOURCE_DIR / filename) == expected, "Exact transport source file")
        if filename != "hosted_batch.py":
            save_new(ROOT / filename, read_bounded(SOURCE_DIR / filename))
    require(set(invocation["transport_source_hashes"]) == {"hosted_batch.py", "hydrate.cjs", "v18_production_batch_once.cjs", "native_adapter_sequential_keys.cjs"}, "Complete reviewed transport source set")
    require(invocation["transport_source_hashes"]["v18_production_batch_once.cjs"] == EXECUTOR_SHA and
            invocation["transport_source_hashes"]["native_adapter_sequential_keys.cjs"] == ADAPTER_SHA, "Exact native executor transport and adapter")
    authority = json.loads(component(invocation["authority"]).read_bytes())
    require(authority.get("schema") == "p196-hosted-v18-exclusive-authority-v1" and
            authority.get("status") == "HOSTED_ONLY_NATIVE_AND_CLOUD_BLOCKED" and
            authority.get("native_production_runner_invocations") == 0 and authority.get("cloud_runner_invocations") == 0 and
            authority.get("native_last_metadata_save_outcome") == "UNKNOWN_PRESERVED" and
            authority.get("cloud_data_preparation_status") == "RUNTIME_REPLACED_BEFORE_SOURCE_EVALUATION" and
            authority.get("root_serializes_all_invocations") is True and
            authority.get("native_and_cloud_execution_forbidden") is True and
            authority.get("other_claim_namespaces_reconciled") is True, "Exact authoritative handoff; no absence inference")
    hydration_file = component(invocation["hydration"])
    hydration = json.loads(hydration_file.read_bytes())
    require(hydration.get("authoritative_checkpoint") == invocation.get("authoritative_checkpoint") ==
            authority.get("authoritative_checkpoint") and hydration.get("historical_production_batches") == invocation["ordinal"] - 1, "Same complete authoritative checkpoint")
    all_refs = list(references(hydration))
    require(len(all_refs) <= 4096, "Bounded component catalog")
    for reference in all_refs:
        component(reference)
    save_new(H / "HYDRATION_MANIFEST.json", hydration_file.read_bytes())
    node = ["node", "--max-old-space-size=6144"]
    child("hydrate", node + ["--expose-gc", str(ROOT / "hydrate.cjs"), str(hydration_file), invocation["hydration"]["sha256"]])
    options = ["--offset", str(invocation["offset"]), "--ordinal", str(invocation["ordinal"]),
               "--executor-sha256", EXECUTOR_SHA, "--runner-key", invocation["runner_source_key"],
               "--publisher-key", invocation["publisher_source_key"]]
    inspection_file = child("inspect", node + [str(ROOT / "v18_production_batch_once.cjs"), "inspect"] + options)
    snapshot = json.loads(read_bounded(inspection_file))
    require(snapshot.get("status") == "DATA_ONLY_READY_INPUT_SNAPSHOT_NO_INTENT_OR_CLAIM" and
            snapshot.get("source_evaluations") == 0 and snapshot.get("model_instances") == 0, "Actual data-only inspection")
    initial_files()
    if invocation["mode"] == "prepare":
        require(invocation.get("native_intent") is None, "Preparation does not carry a runnable intent")
        event("PREPARATION_COMPLETE_NO_PHYSICAL_INVOCATION")
        return invocation
    intent_file = component(invocation["native_intent"])
    intent = json.loads(intent_file.read_bytes())
    require(intent.get("schema") == "p196-native-v18-production-batch-intent-v1" and
            intent.get("status") == "PREEXECUTION_INTENT_SAVED" and intent.get("offset") == invocation["offset"] and
            intent.get("ordinal") == invocation["ordinal"] and intent.get("executor_sha256") == EXECUTOR_SHA, "Exact reviewed native intent transport")
    for field in ("input_bindings", "other_offset_bindings", "source_hashes", "protected_store_sha256", "protected_value_count", "control_bindings"):
        require(intent.get(field) == snapshot.get(field), "Exact externally frozen actual snapshot: " + field)
    require(intent.get("input_bindings", {}).get("checkpoint", {}).get("json_sha256") == invocation["authoritative_checkpoint"]["sha256"], "No complete checkpoint metadata discarded")
    full_options = options + ["--intent-file", str(intent_file), "--intent-sha256", invocation["native_intent"]["sha256"],
                             "--intent-commit", invocation["native_intent"]["commit"], "--intent-path", invocation["native_intent"]["path"]]
    child("save_intent", node + [str(ROOT / "v18_production_batch_once.cjs"), "save-intent"] + full_options)
    event("PRECLAIM_RESOURCE_CHECK", resources=resources())
    claim_frontier(invocation, intent, authority)
    child("run", node + [str(ROOT / "v18_production_batch_once.cjs"), "run"] + full_options, physical=True)
    event("ACTUAL_RUN_COMMAND_EXIT_COLLECTED", run_commands_started=run_commands_started, run_commands_exited=run_commands_exited)
    return invocation

def preserve(invocation, failure):
    run_id = os.environ.get("GITHUB_RUN_ID", "")
    require(run_id.isdigit() and SHA40.fullmatch(os.environ.get("GITHUB_SHA", "")), "Actual job identity for data preservation")
    prefix = "research/checkpoints/13b-hosted-v18-production/actual/run" + run_id + "/"
    tree_entries, files = [], []
    for file in sorted(ROOT.rglob("*")):
        if not file.is_file() or file.is_symlink() or "component_cache" in file.relative_to(ROOT).parts:
            continue
        relative = file.relative_to(ROOT).as_posix()
        parts = []
        with open(file, "rb") as stream:
            index = 0
            while True:
                raw = stream.read(CHUNK)
                if not raw:
                    break
                blob = create_blob(raw)
                part_path = prefix + "files/" + relative + ".part" + str(index).zfill(4)
                tree_entries.append({"path":part_path, "mode":"100644", "type":"blob", "sha":blob})
                parts.append({"index":index, "path":part_path, "blob_sha":blob, "bytes":len(raw), "sha256":sha(raw)})
                index += 1
        if file.stat().st_size == 0:
            blob = create_blob(b"")
            part_path = prefix + "files/" + relative + ".part0000"
            tree_entries.append({"path":part_path, "mode":"100644", "type":"blob", "sha":blob})
            parts.append({"index":0, "path":part_path, "blob_sha":blob, "bytes":0, "sha256":sha(b"")})
        files.append({"path":relative, "bytes":file.stat().st_size, "sha256":file_sha(file), "parts":parts})
    native_outcomes = list((ROOT / "native_journal" / "runs").glob("v18_production_batch_*.outcome.json")) if (ROOT / "native_journal" / "runs").exists() else []
    completed = False
    if len(native_outcomes) == 1 and run_commands_started == run_commands_exited == 1:
        completed = json.loads(read_bounded(native_outcomes[0])).get("status") == "COMPLETED" and failure is None
    manifest = {"schema":"p196-hosted-v18-original-result-preservation-v1",
                "status":"COMPLETED_ACTUAL_BATCH_PENDING_ROOT_PROMOTION" if completed else
                         ("CLAIMED_OR_INTERRUPTED_NO_AUTOMATIC_RETRY" if remote_claim_attempted else "DATA_ONLY_NO_RUNNER"),
                "github_run_id":int(run_id), "github_run_attempt":int(os.environ.get("GITHUB_RUN_ATTEMPT", "0")),
                "source_head":os.environ["GITHUB_SHA"], "node_version":NODE_VERSION,
                "invocation":invocation, "remote_claims":remote_claims, "remote_claim_attempted":remote_claim_attempted, "failure":failure,
                "run_commands_started":run_commands_started, "run_commands_exited":run_commands_exited,
                "physical_model_count":"UNOBSERVED_UNCHANGED_RUNNER", "controls_rerun":0, "raw_queries":0,
                "automatic_retry":False, "publication_or_checkpoint_promotion_performed":False,
                "native_directory_capture_claimed":False, "complete_files":files,
                "scope":"Exact isolated disk journal, callback progress, claims, outcomes, raw output and source/input records; no original native directory modification."}
    raw = canonical(manifest)
    manifest_blob = create_blob(raw)
    tree_entries.append({"path":prefix + "MANIFEST.json", "mode":"100644", "type":"blob", "sha":manifest_blob})
    parent = api("GET", "/git/commits/" + os.environ["GITHUB_SHA"])
    tree = api("POST", "/git/trees", {"base_tree":parent["tree"]["sha"], "tree":tree_entries})
    commit = api("POST", "/git/commits", {"message":"Preserve exact hosted V18 journal and actual process boundary", "tree":tree["sha"], "parents":[os.environ["GITHUB_SHA"]]})
    ref = "refs/heads/p196-hosted-v18-result-" + run_id
    require(api("GET", "/git/ref/" + ref[len("refs/"):], allow404=True) is None, "Result reference is create-only")
    result = api("POST", "/git/refs", {"ref":ref, "sha":commit["sha"]})
    require(result.get("object", {}).get("sha") == commit["sha"] and
            api("GET", "/git/ref/" + ref[len("refs/"):])["object"]["sha"] == commit["sha"], "Exact result reference readback")
    receipt = {"status":manifest["status"], "commit":commit["sha"], "ref":ref, "path":prefix + "MANIFEST.json",
               "sha256":sha(raw), "files":len(files), "run_commands_started":run_commands_started,
               "run_commands_exited":run_commands_exited, "automatic_retry":False}
    save_new(H / "EXTERNAL_PRESERVATION_RECEIPT.json", canonical(receipt))
    print(json.dumps(receipt, separators=(",", ":")), flush=True)

if __name__ == "__main__":
    invocation = None
    failure = None
    try:
        require(len(sys.argv) == 3 and SHA64.fullmatch(sys.argv[2]), "Exact invocation file and SHA256 arguments")
        invocation = main(sys.argv[1], sys.argv[2])
    except BaseException as error:
        failure = {"type":type(error).__name__, "message":str(error)}
        if owned_root and H.exists():
            try:
                save_new(H / "HARNESS_FAILURE.json", canonical(failure))
            except BaseException:
                pass
    finally:
        if owned_root and H.exists():
            try:
                preserve(invocation, failure)
            except BaseException as error:
                failure = {"type":type(error).__name__, "message":str(error), "earlier_failure":failure}
                try:
                    save_new(H / "PRESERVATION_FAILURE.json", canonical(failure))
                except BaseException:
                    pass
    if failure is not None:
        print(json.dumps({"status":"STOPPED_NO_AUTOMATIC_RETRY", "error":failure}, separators=(",", ":")), file=sys.stderr)
        sys.exit(1)
