#!/usr/bin/env python3
"""Two ordered fresh targets; copy511 accepted pairs with the original mixed loader."""
from pathlib import Path, PurePosixPath
import base64, gzip, hashlib, importlib.util, io, json, os, re, resource, signal, stat
import subprocess, sys, time, urllib.error, urllib.parse, urllib.request, zipfile
import concurrent.futures

REPO = "taco-jpg/p196-algorithm"
BRANCH = "ci/d13-nine-six-late-inlet-native01"
WORKFLOW = ".github/workflows/d13-nine-six-late-inlet-native01.yml"
TARGETS = [
    "P196.UniformSixRelaxationProbe.StationaryMixedSevenSeventeenNineSixLateFourReturn",
    "P196.UniformSixRelaxationProbe.StationaryMixedSevenSeventeenNineSixLateInletFiniteWindow",
]
SOURCE_BLOBS = ["3bc584314866d632cc8d6e6238dbbebc30cb3e1e",
                "4a62185a1f3e4c9289ebfb40baab9213217eda3b"]
AUDIT_BLOBS = ["4aa9d3098c296755676a1f60e9111dc6c9b402e2",
               "2689d7b84e58e4779a03a464e009e907c3de8c1b"]
BASE = Path(os.environ["RUNNER_TEMP"]) / "p196-d13-nine-six-late-inlet-native01"
OUT = BASE / "evidence"
TOKEN = os.environ.pop("GH_TOKEN", "")
API = "https://api.github.com/repos/" + REPO
MAX_JSON = 16 * 1024 * 1024
MAX_LOG = 64 * 1024 * 1024
STATE = {
    "schema": "p196.d13.ordered-two-native.v1", "status": "PREPARING",
    "target_order": TARGETS, "target_compilations_requested": 0,
    "same_object_replays_requested": 0, "imported_full_audits_requested": 0,
    "accepted_provider_compilations": 0, "accepted_provider_replays": 0,
    "tool_builds": 0, "stages": [], "original_unknown_reentries": 0,
    "provider_git_requests": 0, "provider_original_actions_acquisitions": 0,
    "passed_prefix_count": 0,
    "targets": [{"index": i, "module": module, "status": "NEVER_ENTERED",
                 "compiled_requests": 0, "replay_requests": 0, "full_audit_requests": 0}
                for i, module in enumerate(TARGETS)],
}
for _index in range(2):
    for _gate in ("compile", "replay", "audit"):
        STATE["target_" + str(_index) + "_" + _gate] = 0
FETCHED = set()

def check(condition, label):
    if not condition:
        raise RuntimeError(label)

def digest_bytes(data):
    return hashlib.sha256(data).hexdigest()

def digest_file(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            h.update(block)
    return h.hexdigest()

def identity(path):
    p = Path(path)
    return {"sha256": digest_file(p), "bytes": p.stat().st_size}

def save(name, value):
    path = OUT / name
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + ".tmp")
    raw = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    with temp.open("wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temp, path)

def persist():
    for index, row in enumerate(STATE["targets"]):
        row["compiled_requests"] = STATE["target_" + str(index) + "_compile"]
        row["replay_requests"] = STATE["target_" + str(index) + "_replay"]
        row["full_audit_requests"] = STATE["target_" + str(index) + "_audit"]
    STATE["target_compilations_requested"] = sum(r["compiled_requests"] for r in STATE["targets"])
    STATE["same_object_replays_requested"] = sum(r["replay_requests"] for r in STATE["targets"])
    STATE["imported_full_audits_requested"] = sum(r["full_audit_requests"] for r in STATE["targets"])
    save("STATE.json", STATE)


def verify_bytes(raw, pin, label):
    check(type(pin["bytes"]) is int and len(raw) == pin["bytes"], label + "_SIZE")
    check(digest_bytes(raw) == pin["sha256"], label + "_SHA256")
    blob = pin.get("blob") or pin.get("git_blob")
    if blob:
        check(hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == blob,
              label + "_GIT_BLOB")

def read_json(path, cap=MAX_JSON):
    raw = Path(path).read_bytes()
    check(len(raw) <= cap, "JSON_SIZE_CAP")
    return json.loads(raw)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

NO_REDIRECT = urllib.request.build_opener(NoRedirect())

def api_json(path):
    check(path.startswith("/") and not path.startswith("//"), "API_PATH")
    req = urllib.request.Request(
        API + path, method="GET",
        headers={"Accept": "application/vnd.github+json",
                 "Authorization": "Bearer " + TOKEN,
                 "X-GitHub-Api-Version": "2022-11-28",
                 "User-Agent": "p196-d13-nine-six-late-inlet-native01"})
    with NO_REDIRECT.open(req, timeout=90) as response:
        raw = response.read(MAX_JSON + 1)
    check(len(raw) <= MAX_JSON, "API_JSON_CAP")
    return json.loads(raw)

def blob_bytes(pin):
    blob = pin.get("blob") or pin.get("git_blob")
    check(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob), "BLOB_ID")
    check(blob not in FETCHED, "DUPLICATE_BLOB_REQUEST")
    FETCHED.add(blob)
    row = api_json("/git/blobs/" + blob)
    check(row.get("sha") == blob and row.get("encoding") == "base64", "BLOB_RESPONSE")
    raw = base64.b64decode("".join(row["content"].split()), validate=True)
    verify_bytes(raw, pin, "BLOB")
    return raw

def immutable_write(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    path.chmod(0o444)

def relative(name):
    p = PurePosixPath(name)
    check(name and not p.is_absolute() and ".." not in p.parts and "\\" not in name,
          "UNSAFE_RELATIVE_PATH")
    return p

def clean_env(extra=None):
    env = {"PATH": "/usr/bin:/bin", "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8",
           "PYTHONDONTWRITEBYTECODE": "1", "LEAN_NUM_THREADS": "1",
           "LEAN_ABORT_ON_PANIC": "1"}
    for name in ("HOME", "TMPDIR"):
        if name in os.environ:
            env[name] = os.environ[name]
    if extra:
        env.update(extra)
    return env

def child_limits(file_bytes=MAX_LOG):
    os.setsid()
    cpus = sorted(os.sched_getaffinity(0))
    check(bool(cpus), "NO_AVAILABLE_CPU")
    os.sched_setaffinity(0, {cpus[0]})
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_AS, (8589934592, 8589934592))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))
    resource.setrlimit(resource.RLIMIT_FSIZE, (file_bytes, file_bytes))

def stage(name, argv, cwd, env, counter=None, wall_seconds=1210, file_bytes=MAX_LOG):
    log = OUT / (name + ".log")
    record = {
        "stage": name, "status": "LAUNCH_REQUESTED", "argv": argv, "cwd": str(cwd),
        "limits": {"cpus": 1, "threads": 1, "address_space_bytes": 8589934592,
                   "cpu_seconds": 1200, "wall_seconds": wall_seconds,
                   "per_file_bytes": file_bytes},
    }
    if counter:
        check(STATE[counter] == 0, "STAGE_ALREADY_REQUESTED")
        STATE[counter] = 1
    STATE["stages"].append(record)
    persist()
    save(name + ".json", record)
    started = time.monotonic()
    usage0 = resource.getrusage(resource.RUSAGE_CHILDREN)
    proc = None
    timed = False
    try:
        with log.open("xb") as output:
            proc = subprocess.Popen(argv, cwd=cwd, env=env, stdout=output,
                                    stderr=subprocess.STDOUT, preexec_fn=lambda: child_limits(file_bytes))
            record.update(status="ENTERED", pid=proc.pid)
            save(name + ".json", record)
            persist()
            while True:
                elapsed = time.monotonic() - started
                if elapsed >= wall_seconds:
                    timed = True
                    os.killpg(proc.pid, signal.SIGKILL)
                    code = proc.wait()
                    break
                try:
                    code = proc.wait(timeout=min(10, wall_seconds - elapsed))
                    break
                except subprocess.TimeoutExpired:
                    save(name + ".heartbeat.json",
                         {"pid": proc.pid, "elapsed_seconds": time.monotonic()-started,
                          "terminal": False})
    except BaseException as exc:
        if proc is not None:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            proc.wait()
        record.update(status="INTERRUPTED_NO_ACCEPTANCE", exception_type=type(exc).__name__)
        save(name + ".json", record)
        persist()
        raise
    usage1 = resource.getrusage(resource.RUSAGE_CHILDREN)
    record.update(status="PASS" if code == 0 and not timed else "FAILED",
                  exit_code=code, wall_timeout=timed,
                  wall_seconds=time.monotonic()-started,
                  cpu_user_seconds=usage1.ru_utime-usage0.ru_utime,
                  cpu_system_seconds=usage1.ru_stime-usage0.ru_stime,
                  maxrss_kib=usage1.ru_maxrss, log=identity(log))
    save(name + ".json", record)
    persist()
    print(json.dumps({"stage": name, "status": record["status"],
                      "exit_code": code, "wall_seconds": record["wall_seconds"]}),
          flush=True)
    check(record["status"] == "PASS", name.upper() + "_FAILED")
    return log

def validate_context(plan):
    check(plan["schema"] == "p196.d13.ordered-two-owned-native-plan.v1", "PLAN_SCHEMA")
    check(plan["repository"] == REPO and plan["branch"] == BRANCH, "PLAN_OWNER")
    check(plan["workflow_path"] == WORKFLOW, "PLAN_WORKFLOW")
    receipt = plan["resolved_predecessor_receipt"]
    check(plan["unresolved_receipt_slots"] == [] and isinstance(receipt, dict) and
          isinstance(receipt.get("blob"), str) and
          re.fullmatch(r"[0-9a-f]{40}", receipt["blob"]) and
          isinstance(receipt.get("sha256"), str) and
          re.fullmatch(r"[0-9a-f]{64}", receipt["sha256"]) and
          type(receipt.get("bytes")) is int and 0 < receipt["bytes"] <= MAX_JSON,
          "ACCEPTED_NINEDEEP_SOURCE08_RECEIPT_REQUIRED")
    check(plan["resolved_scalar_receipt"] == {
          "blob": "cbb43c67c3f538ec96e87178230e6ad51d98f732",
          "sha256": "bec06dcaee4f81e5052c6d3199e6eaead4a47a66d317c6e82121f54ff8bb1fd1",
          "bytes": 7323}, "EXACT_ACCEPTED_LARGE_BEFORE_SOURCE02_RECEIPT")
    check(plan["status"] == "PREPARED_UNENTERED_ROOT_BOUND" and
          plan["candidate_base"]["status"].startswith("ROOT_SELECTED_"),
          "ROOT_CANDIDATE_BINDING_REQUIRED")
    check(all(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value)
              for value in (plan["candidate_base"]["commit"], plan["candidate_base"]["tree"],
                            plan["activation_ancestry"]["parent"])),
          "EXACT_ROOT_CANDIDATE_IDENTITIES")
    check(plan["limits"] == {"address_space_bytes": 8589934592, "cpu_seconds": 1200,
          "wall_seconds": 1210, "cpus": 1, "threads": 1, "per_file_bytes": MAX_LOG,
          "workflow_minutes": 130}, "EXACT_REVIEWED_LIMITS")
    check(plan["accepted_providers"] == 511 and plan["pending_ancestors"] == 0 and
          plan["target_count"] == 2 and plan["internal_new_dependency_count"] == 1,
          "EXACT_SCOPE")
    check([t["module"] for t in plan["targets"]] == TARGETS and
          [t["source"]["blob"] for t in plan["targets"]] == SOURCE_BLOBS and
          [t["audit"]["blob"] for t in plan["targets"]] == AUDIT_BLOBS,
          "EXACT_FROZEN_TARGET_SOURCE_AUDIT_SCOPE")
    check(plan["gate_order"] == ["strict-compile", "official-same-object-replay",
                                "full-imported-caller-axiom-audit"] and
          plan["strict_flags"] == ["-j1", "-s131072", "-DwarningAsError=true"],
          "EXACT_PROOF_GATE_CONTRACT")
    check(os.environ.get("GITHUB_REPOSITORY") == REPO, "REPOSITORY")
    check(os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH, "REF")
    check(os.environ.get("GITHUB_EVENT_NAME") == "push", "EVENT")
    check(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "RERUN_FORBIDDEN")
    event = read_json(os.environ["GITHUB_EVENT_PATH"])
    head = os.environ["GITHUB_SHA"]
    run_id = int(os.environ["GITHUB_RUN_ID"])
    check(event.get("created") is True and event.get("deleted") is False, "FIRST_REF_CREATION_ONLY")
    check(event.get("before") == "0" * 40 and event.get("after") == head, "PUSH_BINDING")
    check(os.environ.get("GITHUB_WORKFLOW_SHA") == head, "WORKFLOW_SHA")
    check(os.environ.get("GITHUB_WORKFLOW_REF") ==
          REPO + "/" + WORKFLOW + "@refs/heads/" + BRANCH, "WORKFLOW_REF")
    actual = api_json("/actions/runs/" + str(run_id))
    check(actual["head_sha"] == head and actual["head_branch"] == BRANCH and
          actual["event"] == "push" and actual["run_attempt"] == 1 and
          actual["path"].split("@")[0] == WORKFLOW, "ACTUAL_RUN_BINDING")
    runs = api_json("/actions/runs?branch=" + urllib.parse.quote(BRANCH, safe="") +
                    "&event=push&per_page=100")
    check(runs["total_count"] == 1 and len(runs["workflow_runs"]) == 1 and
          runs["workflow_runs"][0]["id"] == run_id, "NO_PRIOR_OR_COMPETING_BRANCH_RUN")
    jobs = api_json("/actions/runs/" + str(run_id) + "/jobs?filter=latest&per_page=100")
    check(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1, "ONE_EXPECTED_JOB")
    job = jobs["jobs"][0]
    check(job["name"] == "verify-nine-six-late-inlet" and job["run_id"] == run_id and
          job["head_sha"] == head and job.get("run_attempt", 1) == 1,
          "ACTUAL_JOB_BINDING")
    save("ACTUAL_RUN.json", actual)
    save("ACTUAL_JOB.json", job)
    save("BRANCH_RUNS.json", runs)
    STATE["actual"] = {"run_id": run_id, "run_attempt": 1, "head": head, "branch": BRANCH,
                       "workflow_path": WORKFLOW, "workflow_id": actual["workflow_id"],
                       "job_id": job["id"], "job_name": job["name"]}
    persist()


def download_runtime(plan):
    runtime = plan["runtime"]
    artifact = runtime["artifact"]
    meta = api_json("/actions/artifacts/" + str(artifact["id"]))
    check(meta["id"] == artifact["id"] and meta["name"] == artifact["name"] and
          meta["size_in_bytes"] == artifact["bytes"] and meta["expired"] is False and
          meta["workflow_run"]["id"] == artifact["run_id"] and
          meta["workflow_run"]["head_sha"] == artifact["head_sha"], "RUNTIME_ARTIFACT_METADATA")
    if meta.get("digest") is not None:
        check(meta["digest"] == "sha256:" + artifact["sha256"], "RUNTIME_ARTIFACT_DIGEST")
    save("RUNTIME_ARTIFACT_METADATA.json", meta)
    url = API + "/actions/artifacts/" + str(artifact["id"]) + "/zip"
    req = urllib.request.Request(url, method="GET",
          headers={"Authorization": "Bearer " + TOKEN,
                   "Accept": "application/vnd.github+json",
                   "X-GitHub-Api-Version": "2022-11-28"})
    try:
        response = NO_REDIRECT.open(req, timeout=90)
    except urllib.error.HTTPError as exc:
        check(exc.code in (301, 302, 303, 307, 308), "ARTIFACT_REDIRECT_STATUS")
        url = exc.headers.get("Location", "")
        exc.close()
        parts = urllib.parse.urlparse(url)
        check(parts.scheme == "https" and parts.username is None and parts.password is None and
              parts.hostname is not None and
              (parts.hostname.endswith(".blob.core.windows.net") or
               parts.hostname.endswith(".githubusercontent.com") or
               parts.hostname.endswith(".actions.githubusercontent.com") or
               parts.hostname.endswith(".amazonaws.com")), "ARTIFACT_REDIRECT_HOST")
        response = urllib.request.urlopen(urllib.request.Request(url, method="GET"), timeout=120)
    bundle = BASE / "original-runtime.zip"
    h = hashlib.sha256()
    count = 0
    started = time.monotonic()
    with response, bundle.open("xb") as output:
        for block in iter(lambda: response.read(1048576), b""):
            count += len(block)
            check(count <= artifact["bytes"] and time.monotonic()-started <= 1200,
                  "RUNTIME_DOWNLOAD_BOUND")
            h.update(block)
            output.write(block)
    check(count == artifact["bytes"] and h.hexdigest() == artifact["sha256"],
          "RUNTIME_ZIP_IDENTITY")
    destination = BASE / "runtime-download"
    destination.mkdir()
    expected = {"export_receipt.json": 16*1024*1024,
                "runtime_manifest.json": 16*1024*1024,
                "runtime.tar.gz": 600*1024*1024}
    with zipfile.ZipFile(bundle) as archive:
        infos = archive.infolist()
        index = {
            "schema": "p196.d13.runtime-zip-index.v1",
            "archive": {"sha256": h.hexdigest(), "bytes": count},
            "required_basenames": sorted(expected),
            "members": [
                {"ordinal": number, "filename": info.filename,
                 "original_filename": info.orig_filename,
                 "is_directory": info.is_dir(),
                 "create_system": info.create_system,
                 "external_attributes": info.external_attr,
                 "unix_mode": info.external_attr >> 16,
                 "file_type": stat.S_IFMT(info.external_attr >> 16),
                 "uncompressed_bytes": info.file_size,
                 "compressed_bytes": info.compress_size,
                 "crc32": info.CRC, "compression_type": info.compress_type,
                 "flag_bits": info.flag_bits, "header_offset": info.header_offset}
                for number, info in enumerate(infos)],
        }
        save("RUNTIME_ZIP_INDEX.json", index)
        STATE["runtime_zip_index"] = identity(OUT / "RUNTIME_ZIP_INDEX.json")
        persist()
        candidates = {name: [] for name in expected}
        for number, info in enumerate(infos):
            leaf = info.filename.replace("\\", "/").rstrip("/").rsplit("/", 1)[-1]
            if leaf in candidates:
                candidates[leaf].append((number, info))
        check(all(len(rows) == 1 for rows in candidates.values()),
              "RUNTIME_ZIP_REQUIRED_UNIQUE")
        selected = {}
        prefixes = set()
        for name in expected:
            number, info = candidates[name][0]
            raw_name = info.orig_filename
            path = relative(raw_name)
            check(raw_name == info.filename and raw_name == str(path) and
                  all(ord(ch) >= 32 and ord(ch) != 127 for ch in raw_name) and
                  all(":" not in part for part in path.parts) and path.name == name,
                  "RUNTIME_ZIP_REQUIRED_SAFE_PATH")
            mode = info.external_attr >> 16
            check(not info.is_dir() and not (info.external_attr & 0x10) and
                  stat.S_IFMT(mode) in (0, stat.S_IFREG) and
                  not (info.flag_bits & 1) and
                  0 <= info.file_size <= expected[name],
                  "RUNTIME_ZIP_REQUIRED_REGULAR_MEMBER")
            prefixes.add(str(path.parent))
            selected[name] = (number, info)
        check(len(prefixes) == 1, "RUNTIME_ZIP_REQUIRED_COMMON_PREFIX")
        selection = {
            "schema": "p196.d13.runtime-zip-selection.v1",
            "status": "SAFE_MEMBERS_RESOLVED_COPY_PENDING",
            "index": STATE["runtime_zip_index"],
            "common_prefix": next(iter(prefixes)),
            "selected": [
                {"basename": name, "ordinal": selected[name][0],
                 "archive_path": selected[name][1].filename,
                 "destination_basename": name}
                for name in expected],
            "ignored_member_count": len(infos) - len(selected),
            "ignored_members_opened": 0, "copied": [],
        }
        save("RUNTIME_ZIP_SELECTION.json", selection)
        STATE["runtime_zip_selection"] = identity(OUT / "RUNTIME_ZIP_SELECTION.json")
        persist()
        for name in expected:
            number, info = selected[name]
            path = destination / name
            count = 0
            member_hash = hashlib.sha256()
            with archive.open(info) as source, path.open("xb") as output:
                for block in iter(lambda: source.read(1048576), b""):
                    count += len(block)
                    check(count <= info.file_size, "RUNTIME_ZIP_MEMBER_BOUND")
                    member_hash.update(block)
                    output.write(block)
            check(count == info.file_size, "RUNTIME_ZIP_MEMBER_SIZE")
            path.chmod(0o444)
            selection["copied"].append(
                {"basename": name, "ordinal": number, "archive_path": info.filename,
                 "sha256": member_hash.hexdigest(), "bytes": count,
                 "zip_crc_checked_by_reader": True})
            selection["status"] = ("EXACT_THREE_SELECTED_MEMBERS_COPIED"
                                   if len(selection["copied"]) == len(expected)
                                   else "SELECTED_COPY_IN_PROGRESS")
            save("RUNTIME_ZIP_SELECTION.json", selection)
            STATE["runtime_zip_selection"] = identity(OUT / "RUNTIME_ZIP_SELECTION.json")
            persist()
    boot = BASE / "runtime_bootstrap.py"
    immutable_write(boot, blob_bytes(runtime["bootstrap"]))
    boot_temp = BASE / "bootstrap-temp"
    boot_temp.mkdir()
    env = clean_env({"RUNNER_TEMP": str(boot_temp), "P196_RUNTIME_DOWNLOAD": str(destination)})
    check(runtime["restore_file_limit_bytes"] == 2147483648, "RUNTIME_RESTORE_FILE_LIMIT")
    stage("runtime-restore", [sys.executable, str(boot)], BASE, env,
          file_bytes=runtime["restore_file_limit_bytes"])
    old_root = boot_temp / "p196-2fda-native162"
    runtime_receipt = read_json(old_root / "evidence/runtime.json")
    check(runtime_receipt["status"] == "PASSED" and runtime_receipt["tool_builds"] == 0 and
          runtime_receipt["provider_compilations"] == 0 and
          runtime_receipt["provider_replays"] == 0, "ORIGINAL_RUNTIME_RESTORE")
    tools = old_root / "tools"
    lean = tools / "runtime/toolchain/bin/lean"
    checker = tools / "runtime/checker/.lake/build/bin/lean4checker"
    check(identity(lean) == runtime["compiler"] and identity(checker) == runtime["checker"],
          "EXACT_RUNTIME_BINARIES")
    save("RUNTIME_RESTORATION.json", runtime_receipt)
    for name in ("export_receipt.json", "runtime_manifest.json"):
        immutable_write(OUT / "runtime-originals" / name, (destination / name).read_bytes())
    return lean, checker, tools, read_json(destination / "runtime_manifest.json")

def copy_fetch_reserved(copy_root, pin):
    blob = pin["blob"]
    entry = {"blob": blob, "event": "SINGLE_GET_ENTRY", "method": "GET",
             "path": "/git/blobs/" + blob, "retry": False}
    immutable_write(OUT / "provider-copy/fetch-entries" / (blob + ".json"),
                    (json.dumps(entry, sort_keys=True) + "\n").encode())
    started = time.monotonic()
    req = urllib.request.Request(
        API + "/git/blobs/" + blob, method="GET",
        headers={"Accept": "application/vnd.github+json",
                 "Authorization": "Bearer " + TOKEN,
                 "X-GitHub-Api-Version": "2022-11-28",
                 "User-Agent": "p196-d13-nine-six-late-inlet-native01"})
    opener = urllib.request.build_opener(NoRedirect())
    with opener.open(req, timeout=90) as response:
        body = response.read(MAX_JSON + 1)
    check(len(body) <= MAX_JSON, "API_JSON_CAP")
    row = json.loads(body)
    check(row.get("sha") == blob and row.get("encoding") == "base64",
          "COPY_BLOB_RESPONSE")
    raw = base64.b64decode("".join(row["content"].split()), validate=True)
    check(row.get("size") == len(raw) and len(raw) == pin["bytes"],
          "COPY_BLOB_RESPONSE_SIZE")
    check(hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
          == blob, "COPY_MANDATORY_GIT_IDENTITY")
    if pin.get("sha256") is not None:
        check(digest_bytes(raw) == pin["sha256"], "COPY_PRESENT_CARRIER_SHA256")
    envelope = {"transport": "github_git_blob_api_base64", "blob": blob,
                "response": row}
    incoming = copy_root / "incoming" / (blob + ".json")
    immutable_write(incoming, (json.dumps(envelope, sort_keys=True) + "\n").encode())
    return {"blob": blob, "status": "RESPONSE_PRESERVED",
            "incoming": identity(incoming), "wall_seconds": time.monotonic() - started}


def copy_fetch_batch(copylib, selected):
    failed_wave = None
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as executor:
        for offset in range(0, len(selected), 4):
            wave = selected[offset:offset + 4]
            wave_id = STATE.get("provider_fetch_waves", 0)
            STATE["provider_fetch_waves"] = wave_id + 1
            report = {"wave": wave_id, "planned": [pin["blob"] for pin in wave],
                      "reserved": [], "submission_entries": [], "submitted": [],
                      "outcomes": [], "scheduling_failure": None,
                      "status": "RESERVING", "executor_drained": False}
            STATE["provider_fetch_wave"] = report
            pending = []
            current = None
            try:
                for pin in wave:
                    blob = pin["blob"]
                    current = blob
                    check(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                          "COPY_BLOB_ID")
                    check(type(pin["bytes"]) is int and 0 < pin["bytes"] <= MAX_JSON,
                          "COPY_CARRIER_SIZE_BOUND")
                    check(pin.get("sha256") is None or
                          re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]),
                          "COPY_OPTIONAL_SHA256")
                    check(blob not in FETCHED, "DUPLICATE_COPY_BLOB_REQUEST")
                    reserved = copylib.reserve([blob])
                    check(len(reserved) == 1 and reserved[0] == pin,
                          "EXACT_COPY_RESERVATION")
                    FETCHED.add(blob)
                    report["reserved"].append(blob)
                report["status"] = "SUBMITTING"
                for pin in wave:
                    blob = pin["blob"]
                    current = blob
                    STATE["provider_git_requests"] += 1
                    report["submission_entries"].append(blob)
                    STATE["provider_copy_phase"] = {
                        "status": "GET_SUBMISSION_ENTERED", "wave": wave_id, "blob": blob}
                    persist()
                    future = executor.submit(copy_fetch_reserved, copylib.ROOT, pin)
                    pending.append((pin, future))
                    report["submitted"].append(blob)
            except BaseException as error:
                report["scheduling_failure"] = {
                    "blob": current, "exception_type": type(error).__name__,
                    "failure_label": str(error) if type(error) is RuntimeError else None}
            for pin, future in pending:
                try:
                    outcome = future.result()
                    check(outcome["blob"] == pin["blob"] and
                          outcome["status"] == "RESPONSE_PRESERVED",
                          "COPY_WORKER_RESULT_IDENTITY")
                    report["outcomes"].append(outcome)
                except BaseException as error:
                    report["outcomes"].append({
                        "blob": pin["blob"], "status": "FETCH_NOT_VERIFIED",
                        "exception_type": type(error).__name__,
                        "failure_label": str(error) if type(error) is RuntimeError else None,
                        "http_status": error.code
                            if isinstance(error, urllib.error.HTTPError) else None})
            report["reserved_not_confirmed_submitted"] = [
                blob for blob in report["reserved"] if blob not in report["submitted"]]
            failed = (report["scheduling_failure"] is not None or
                      len(report["outcomes"]) != len(wave) or
                      any(row["status"] != "RESPONSE_PRESERVED"
                          for row in report["outcomes"]))
            report["status"] = ("FAILED_AWAITING_EXECUTOR_DRAIN" if failed
                                else "ALL_WAVE_RESPONSES_PRESERVED")
            save("provider-copy/fetch-waves/" + str(wave_id).zfill(4) + ".json", report)
            STATE["provider_copy_phase"] = {
                "status": report["status"], "wave": wave_id,
                "preserved_responses": sum(row["status"] == "RESPONSE_PRESERVED"
                                           for row in report["outcomes"])}
            persist()
            if failed:
                failed_wave = report
                break
    if failed_wave is not None:
        failed_wave["executor_drained"] = True
        failed_wave["status"] = "FAILED_DRAINED_NO_RETRY"
        failed_wave["final_response_observations"] = []
        for blob in failed_wave["reserved"]:
            incoming = copylib.ROOT / "incoming" / (blob + ".json")
            entry = OUT / "provider-copy/fetch-entries" / (blob + ".json")
            failed_wave["final_response_observations"].append({
                "blob": blob, "get_entry_record_present": entry.is_file(),
                "incoming": identity(incoming) if incoming.is_file() else None,
                "qualification": "Presence is retained evidence; it does not admit a failed wave."})
        save("provider-copy/fetch-waves/" +
             str(failed_wave["wave"]).zfill(4) + ".json", failed_wave)
        STATE["provider_copy_phase"] = {
            "status": "FAILED_DRAINED_NO_RETRY", "wave": failed_wave["wave"]}
        persist()
        raise RuntimeError("COPY_FETCH_WAVE_FAILED_NO_RETRY")
    STATE["provider_copy_phase"] = {"status": "FETCH_POOL_CLOSED_BEFORE_INGEST"}
    persist()
    copylib.ingest()
    check(not read_json(copylib.ROOT / "STATE.json")["artifacts"],
          "NO_ORIGINAL_PROVIDER_ARTIFACT_REQUEST")
    copylib.materialize()


def restore_inputs(plan):
    provider_pin = plan["provider_manifest"]
    raw_manifest = blob_bytes(provider_pin)
    selected = json.loads(raw_manifest)
    check(selected["schema"] == "p196.d13.nine-six-late-inlet-accepted-copy.v1" and
          selected["repository"] == REPO and selected["target_order"] == TARGETS,
          "EXACT_PROVIDER_MANIFEST_SCOPE")
    rows = selected["routes"]
    original_projection = {
        "routes": rows[:510], "archive_catalogs": selected["archive_catalogs"],
        "runtime_external": selected["runtime_external"]}
    projection_raw = json.dumps(original_projection, sort_keys=True,
                                separators=(",", ":"), ensure_ascii=False).encode()
    check(digest_bytes(projection_raw) ==
          "245995b800ff714d6dc5d9b31b994c3fd4804405c72408f0a78db1fe0828e1d5",
          "ORIGINAL_509_AND_ACCEPTED_SCALAR_ROUTES_LITERAL")
    known = {row["module"] for row in rows}
    check(len(rows) == 511 and len(known) == 511 and not known.intersection(TARGETS),
          "EXACT_511_PROVIDER_UNION")
    predecessor = [row for row in rows if row["module"] ==
        "P196.UniformSixRelaxationProbe.StationaryMixedSevenSeventeenNineDeepHistory"]
    check(len(predecessor) == 1 and predecessor[0]["source"]["blob"] ==
          "e72c04ab0bd80e39a4ddc9b3fa2fc34a5cefa097" and
          predecessor[0]["accepted_record"]["document"] == plan["resolved_predecessor_receipt"],
          "EXACT_ACCEPTED_NINEDEEP_SOURCE08_ROUTE")
    scalar = [row for row in rows if row["module"] ==
        "P196.UniformSixRelaxationProbe.StationaryNineDeepLargeBefore"]
    check(len(scalar) == 1 and scalar[0]["source"]["blob"] ==
          "76ed051670c379c7b1e2bdf639f31eee64c8e478" and
          scalar[0]["object"]["sha256"] ==
          "842c708de25eaa31f0fa713acc9649a44124c9f290ffeef1de3735a1caf70caf" and
          scalar[0]["object"]["bytes"] == 506472 and
          scalar[0]["carrier"]["locator"]["blob"] ==
          "7a015f1cfdf2830637987790ce62717cc0e4e2fa" and
          scalar[0]["accepted_record"]["document"] == plan["resolved_scalar_receipt"],
          "EXACT_ACCEPTED_LARGE_BEFORE_SOURCE02_ROUTE")
    check(selected["counts"]["modules"] == 511 and
          selected["counts"]["source_files"] == 511 and
          selected["counts"]["object_files"] == 511, "EXACT_PROVIDER_FILE_COUNTS")
    external = set(selected["runtime_external"])
    check(len(external) == len(selected["runtime_external"]) and
          not external.intersection(known), "RUNTIME_PROJECT_SEPARATION")
    expected_paths = set()
    archive_source_blobs = set()
    for row in rows:
        module = row["module"]
        check(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*",
                           module), "COPY_MODULE_IDENTIFIER")
        module_path = module.replace(".", "/")
        for kind, extension, directory in (("source", ".lean", "sources"),
                                            ("object", ".olean", "lib")):
            pin = row[kind]
            check(pin["path"] == directory + "/" + module_path + extension,
                  "COPY_EXACT_OUTPUT_PATH")
            check(type(pin["bytes"]) is int and 0 < pin["bytes"] <= MAX_LOG and
                  re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]), "COPY_DECODED_PIN")
            check(pin["path"] not in expected_paths, "COPY_OUTPUT_PATH_UNIQUE")
            expected_paths.add(pin["path"])
        check(re.fullmatch(r"[0-9a-f]{40}", row["source"]["blob"]), "COPY_SOURCE_GIT")
        check(all(dep in known or dep in external for dep in row["imports"]),
              "COPY_LITERAL_PROVIDER_GRAPH_CLOSED")
        carrier = row["carrier"]
        q = carrier["locator"]
        if carrier.get("archive_catalog"):
            check(carrier["archive_catalog"] in selected["archive_catalogs"],
                  "COPY_DECLARED_ARCHIVE")
            source_binding = q.get("source_binding") or q.get("source_member")
            if source_binding:
                check(source_binding["bytes"] == row["source"]["bytes"] and
                      source_binding["sha256"] == row["source"]["sha256"],
                      "COPY_ARCHIVE_SOURCE_BINDING")
                archive_source_blobs.add(row["source"]["blob"])
        else:
            check(re.fullmatch(r"[0-9a-f]{40}", q["blob"]) and
                  type(q["bytes"]) is int and q["bytes"] > 0,
                  "COPY_INDIVIDUAL_CARRIER")
    check(len(archive_source_blobs) == 128, "COPY_ARCHIVE_SOURCE_REUSE_COUNT")
    check(sum(row["source"]["bytes"] for row in rows) ==
          selected["counts"]["source_bytes"] and
          sum(row["object"]["bytes"] for row in rows) ==
          selected["counts"]["object_bytes"], "COPY_DECODED_TOTALS")
    copy_root = BASE / "provider-copy"
    copy_root.mkdir()
    library_file = copy_root / "restore477.py"
    immutable_write(library_file, blob_bytes(plan["copy_library"]))
    # The saved program remains literal. Only its explicit data-root and
    # manifest-hash globals are configured for this fresh 511-pair projection.
    spec = importlib.util.spec_from_file_location("p196_copy511_original477", library_file)
    check(spec is not None and spec.loader is not None, "COPY_LIBRARY_IMPORT_SPEC")
    copylib = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(copylib)
    copylib.ROOT = copy_root
    copylib.PAYLOAD = BASE / "providers"
    copylib.MANIFEST_SHA = provider_pin["sha256"]
    immutable_write(copy_root / "LOCATORS477.json", raw_manifest)
    immutable_write(OUT / "PROVIDER_MANIFEST.json", raw_manifest)
    immutable_write(OUT / "provider-copy/restore477.py", library_file.read_bytes())
    save("COPY_LIBRARY_BINDING.json", {
        "original_program": plan["copy_library"], "current_manifest": provider_pin,
        "ROOT": str(copylib.ROOT), "PAYLOAD": str(copylib.PAYLOAD),
        "MANIFEST_SHA": copylib.MANIFEST_SHA,
        "allowed_top_level_calls": ["init", "reserve", "ingest", "materialize", "imports_of"],
        "original_program_bytes_unchanged": True,
        "historical_477_library_labels": "Inert history; current wrapper enforces511.",
        "original_provider_artifact_acquisitions": 0})
    copylib.init()
    carrier_plan = read_json(copy_root / "CARRIER_PLAN.json")["carriers"]
    direct = []
    parts = []
    for blob, pin in carrier_plan.items():
        roles = pin["roles"]
        if any(role["kind"] == "archive_part" for role in roles):
            parts.append(pin)
        elif not (blob in archive_source_blobs and
                  all(role["kind"] == "source" for role in roles)):
            direct.append(pin)
    check(len(carrier_plan) == 967 and len(direct) == 764 and len(parts) == 75,
          "EXACT_BOUNDED_COPY_REQUEST_SET")
    # Direct sources include the two returned-twelve sources without an
    # archive source binding. They are installed before any archive is opened.
    copy_fetch_batch(copylib, direct)
    copy_fetch_batch(copylib, parts)
    check(STATE["provider_git_requests"] == 839 and not read_json(copylib.ROOT / "STATE.json")["artifacts"],
          "EXACT_COPY_REQUEST_ACCOUNTING")
    library = copylib.PAYLOAD / "lib"
    source_root = copylib.PAYLOAD / "sources"
    restored = []
    for row in rows:
        paths = {kind: copylib.PAYLOAD / relative(row[kind]["path"])
                 for kind in ("source", "object")}
        for kind in ("source", "object"):
            check(paths[kind].is_file() and not paths[kind].is_symlink(),
                  "COPIED_FILE_REGULAR")
            verify_bytes(paths[kind].read_bytes(), row[kind], "COPIED_" + kind.upper())
            paths[kind].chmod(0o444)
        check(copylib.imports_of(paths["source"].read_text()) == row["imports"],
              "COPY_PROVIDER_IMPORTS")
        restored.append({
            "module": row["module"], "source": str(paths["source"]),
            "source_identity": row["source"], "object": str(paths["object"]),
            "object_identity": row["object"], "original_carrier": row["carrier"],
            "accepted_record": row["accepted_record"],
            "route_document": row["route_document"],
            "route_selector": row["route_selector"], "imports": row["imports"],
            "provider_compile": 0, "provider_replay": 0})
    actual_paths = {str(path.relative_to(copylib.PAYLOAD))
                    for path in copylib.PAYLOAD.rglob("*") if path.is_file()}
    check(actual_paths == expected_paths and len(actual_paths) == 1022,
          "EXACT_1022_COPIED_FILES")
    copy_state = read_json(copylib.ROOT / "STATE.json")
    check(len(copy_state["files"]) == 1022 and
          all(x["status"] == "VERIFIED" for x in copy_state["carriers"].values()),
          "COPY_NO_UNRESOLVED_FETCH")
    save("ACCEPTED_PROVIDER_RESTORATION.json", {
        "status": "EXACT_511_ACCEPTED_PAIRS_COPY_ONLY", "providers": restored,
        "source_files": 511, "object_files": 511,
        "accepted_compile": 0, "accepted_replay": 0,
        "original_provider_artifact_acquisitions": 0,
        "unique_git_carriers_requested": STATE["provider_git_requests"],
        "source_requests_reused_from_exact_archives": 128,
        "original_manifest": provider_pin, "original_loader": plan["copy_library"],
        "original_qualifications": selected["original_qualifications"]})
    targets = plan["targets"]
    check(len(targets) == 2 and [t["module"] for t in targets] == TARGETS,
          "EXACT_TWO_TARGETS")
    prepared = []
    for index, target in enumerate(targets):
        check(target["index"] == index and
              target["requires_passed_targets"] == ([] if index == 0 else [0]),
              "EXACT_TARGET_DEPENDENCY_ORDER")
        module = target["module"]
        target_dir = OUT / ("targets/" + str(index).zfill(2))
        target_dir.mkdir(parents=True)
        source = BASE / "source" / (module.replace(".", "/") + ".lean")
        audit = target_dir / "FULL_AUDIT.lean"
        raw = blob_bytes(target["source"])
        check(copylib.imports_of(raw.decode()) == target["imports"], "TARGET_IMPORTS")
        check(all(dep in known or dep in TARGETS[:index]
                  for dep in target["imports"]), "TARGET_CLOSED_ORDERED_IMPORTS")
        check(not re.search(rb"\b(sorry|admit|native_decide)\b", raw) and
              not re.search(rb"(?m)^\s*(axiom|opaque)\s", raw), "TARGET_SOURCE_POLICY")
        immutable_write(source, raw)
        immutable_write(target_dir / "SOURCE.lean", raw)
        audit_raw = blob_bytes(target["audit"])
        check(copylib.imports_of(audit_raw.decode()) == [module], "FULL_AUDIT_IMPORT")
        immutable_write(audit, audit_raw)
        selectors = re.findall(r"(?m)^#print axioms\s+([A-Za-z0-9_.]+)\s*$",
                               audit_raw.decode())
        check(selectors == target["audit_selectors"], "FULL_AUDIT_EXACT_SELECTORS")
        prepared.append({"target": target, "source": source, "audit": audit,
                         "evidence": target_dir})
    STATE["provider_copy_phase"] = {"status": "COMPLETE", "pairs": 511, "files": 1022}
    STATE["provider_restoration"] = identity(OUT / "ACCEPTED_PROVIDER_RESTORATION.json")
    STATE["runtime_external"] = selected["runtime_external"]
    persist()
    return prepared, library, restored


def chain_integrity(tools, manifest, restored, plan, prepared, passed, current):
    item = prepared[current]
    target_view = dict(plan)
    target_view["target"] = item["target"]
    integrity(tools, manifest, restored, target_view, item["source"], item["audit"])
    for item in prepared:
        for name in ("source", "audit"):
            pin = item["target"][name]
            check(identity(item[name]) == {"sha256": pin["sha256"], "bytes": pin["bytes"]},
                  "CHAIN_SELECTED_INPUT_CHANGED")
    for row in passed:
        check(identity(row["object_path"]) == row["object_identity"] and
              identity(row["evidence_object"]) == row["object_identity"],
              "PASSED_PREFIX_OBJECT_CHANGED")
    sysroot = Path(STATE["sysroot"])
    for module in STATE["runtime_external"]:
        path = sysroot / "lib/lean" / (module.replace(".", "/") + ".olean")
        check(path.is_file() and not path.is_symlink(), "RUNTIME_EXTERNAL_IMPORT_MISSING")


def integrity(tools, manifest, restored, plan, source, audit, produced=None):
    original = read_json(OUT / "RUNTIME_RESTORATION.json")["original_manifest"]
    manifest_path = OUT / "runtime-originals/runtime_manifest.json"
    observed_manifest = identity(manifest_path)
    manifest_payload_matches = read_json(manifest_path) == manifest
    paths = [relative(row["path"]) for row in manifest["files"]]
    listed_paths = {str(path) for path in paths}
    parent_paths = {str(parent) for path in paths for parent in path.parents
                    if parent != PurePosixPath(".")}
    implicit_paths = parent_paths - listed_paths
    expected_paths = listed_paths | parent_paths
    actual_paths = {str(path.relative_to(tools)) for path in tools.rglob("*")}
    parent_conflicts = [
        row["path"] for row, path in zip(manifest["files"], paths)
        if str(path) in parent_paths and row["type"] != "directory"]
    implicit_directories = []
    for name in sorted(implicit_paths):
        path = tools / relative(name)
        present = path.exists() or path.is_symlink()
        implicit_directories.append({
            "path": name, "present": present, "is_directory": path.is_dir(),
            "is_symlink": path.is_symlink(),
            "mode": stat.S_IMODE(path.lstat().st_mode) if present else None})
    comparison = {
        "original_manifest": original, "observed_manifest": observed_manifest,
        "manifest_payload_matches": manifest_payload_matches,
        "manifest_records": len(paths), "canonical_listed_members": len(listed_paths),
        "extraction_members": len(expected_paths), "actual_members": len(actual_paths),
        "root_is_directory": tools.is_dir(), "root_is_symlink": tools.is_symlink(),
        "canonical_path_aliases": [
            {"manifest_path": row["path"], "filesystem_path": str(path)}
            for row, path in zip(manifest["files"], paths) if row["path"] != str(path)],
        "listed_parent_type_conflicts": parent_conflicts,
        "implicit_parent_directories": implicit_directories,
        "missing_manifested_members": sorted(listed_paths - actual_paths),
        "paths_not_listed_in_manifest": sorted(actual_paths - listed_paths),
        "missing_extraction_members": sorted(expected_paths - actual_paths),
        "unexpected_extraction_members": sorted(actual_paths - expected_paths),
        "semantics": "Manifest paths use the original bootstrap's PurePosixPath semantics. "
                     "Only proper parent directories necessarily created by its "
                     "mkdir(parents=True) are added; no extra file or symlink is allowed."}
    comparison_path = OUT / "RUNTIME_MEMBER_COMPARISON.json"
    receipt = (read_json(comparison_path) if comparison_path.is_file() else
               {"schema": "p196.d13.runtime-member-comparison.v1", "checks": []})
    comparison["check_index"] = len(receipt["checks"])
    comparison["target_object_present"] = produced is not None
    receipt["checks"].append(comparison)
    save("RUNTIME_MEMBER_COMPARISON.json", receipt)
    STATE["runtime_member_comparison"] = identity(comparison_path)
    persist()
    check(observed_manifest == {"sha256": original["sha256"], "bytes": original["bytes"]} and
          manifest_payload_matches, "RUNTIME_ORIGINAL_MANIFEST_UNCHANGED")
    check(len(paths) == len(listed_paths) and
          all(path.parts and path.parts[0] == "runtime" for path in paths) and
          not parent_conflicts, "RUNTIME_MANIFEST_PATH_SEMANTICS")
    check(tools.is_dir() and not tools.is_symlink(), "RUNTIME_ROOT_DIRECTORY")
    check(actual_paths == expected_paths, "RUNTIME_EXACT_MEMBER_SET")
    check(all(row["present"] and row["is_directory"] and not row["is_symlink"]
              for row in implicit_directories), "RUNTIME_IMPLICIT_PARENT_DIRECTORIES")
    for row in manifest["files"]:
        p = tools / relative(row["path"])
        if row["type"] == "file":
            check(p.is_file() and not p.is_symlink() and
                  identity(p) == {"sha256": row["sha256"], "bytes": row["bytes"]} and
                  stat.S_IMODE(p.stat().st_mode) == row["mode"], "RUNTIME_POSTCHECK_FILE")
        elif row["type"] == "symlink":
            check(p.is_symlink() and os.readlink(p) == row["target"], "RUNTIME_POSTCHECK_LINK")
            p.resolve(strict=True).relative_to(tools.resolve())
        else:
            check(row["type"] == "directory" and p.is_dir() and not p.is_symlink() and
                  stat.S_IMODE(p.stat().st_mode) == row["mode"], "RUNTIME_POSTCHECK_DIRECTORY")
    for row in restored:
        for key in ("source", "object"):
            pin = row[key + "_identity"]
            check(identity(row[key]) == {"sha256": pin["sha256"], "bytes": pin["bytes"]},
                  "ACCEPTED_INPUT_CHANGED")
    for p, pin in ((source, plan["target"]["source"]), (audit, plan["target"]["audit"])):
        check(identity(p) == {"sha256": pin["sha256"], "bytes": pin["bytes"]},
              "SELECTED_INPUT_CHANGED")
    if produced:
        check(identity(produced[0]) == produced[1], "TARGET_OBJECT_CHANGED")


def emit_file(path, label, cap):
    if not path.is_file():
        return {"label": label, "status": "NOT_PRODUCED"}
    pin = identity(path)
    if pin["bytes"] > cap:
        row = {"label": label, "status": "EXACT_ARTIFACT_ONLY_TRANSPORT_CAP", **pin}
        print("D13_CELL_FILE_OMITTED " + json.dumps(row, separators=(",", ":")), flush=True)
        return row
    raw = path.read_bytes()
    encoded = base64.b64encode(raw).decode("ascii")
    parts = (len(encoded) + 65535) // 65536
    row = {"label": label, "status": "RAW_BASE64_COMPLETE", **pin,
           "computed_git_blob": hashlib.sha1(
               b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
           "base64_characters": len(encoded), "parts": parts, "chunk_characters": 65536}
    print("D13_CELL_FILE_BEGIN " + json.dumps(row, separators=(",", ":")), flush=True)
    for i in range(parts):
        print("D13_CELL_FILE_PART " + json.dumps(
            {"label": label, "part": i, "data": encoded[i*65536:(i+1)*65536]},
            separators=(",", ":")), flush=True)
    print("D13_CELL_FILE_END " + json.dumps(
        {"label": label, "sha256": pin["sha256"], "parts": parts},
        separators=(",", ":")), flush=True)
    return row

def emit_job_log(plan):
    labels = [
        ("STATE.json", 2*1024*1024),
        ("RUNTIME_ZIP_INDEX.json", 4*1024*1024),
        ("RUNTIME_ZIP_SELECTION.json", 4*1024*1024),
        ("RUNTIME_MEMBER_COMPARISON.json", 4*1024*1024),
        ("ORIGINAL_RUNTIME_RESTORE_STATE.json", 2*1024*1024),
        ("runtime-restore.log", 4*1024*1024),
        ("ACCEPTED_PROVIDER_RESTORATION.json", 4*1024*1024),
        ("COPY_LIBRARY_BINDING.json", 2*1024*1024),
        ("provider-copy/STATE.json", 4*1024*1024),
        ("provider-copy/JOURNAL.jsonl", 4*1024*1024)]
    for index in range(2):
        prefix = "targets/" + str(index).zfill(2) + "/"
        labels.extend([
            (prefix + "strict-compile.log", 4*1024*1024),
            (prefix + "official-same-object-replay.log", 4*1024*1024),
            (prefix + "full-imported-caller-axiom-audit.log", 4*1024*1024),
            (prefix + "OBJECT.olean", 16*1024*1024),
            (prefix + "OBJECT.olean.gz.b64", 4*1024*1024),
            (prefix + "DIAGNOSTIC_OBJECT_NOT_ACCEPTED.olean", 16*1024*1024)])
    transmitted = [emit_file(OUT/name, name, cap) for name, cap in labels]
    receipt = {
        "schema": "p196.d13.ordered-two-final-job-log.v1",
        "status": STATE["status"], "actual": STATE.get("actual"),
        "target_order": TARGETS, "targets": STATE["targets"],
        "stages": STATE["stages"], "passed_prefix_count": STATE["passed_prefix_count"],
        "later_targets": [
            {"index": row["index"], "module": row["module"], "status": row["status"]}
            for row in STATE["targets"] if row["status"] == "NEVER_ENTERED"],
        "final_failed_run_prefix_integrity": STATE.get("failed_run_prefix_integrity"),
        "compiled_requests": STATE["target_compilations_requested"],
        "replay_requests": STATE["same_object_replays_requested"],
        "full_audit_requests": STATE["imported_full_audits_requested"],
        "accepted_provider_compilations": 0, "accepted_provider_replays": 0,
        "provider_manifest": plan["provider_manifest"],
        "provider_restoration": STATE.get("provider_restoration"),
        "provider_git_requests": STATE["provider_git_requests"],
        "provider_original_actions_acquisitions": 0,
        "copy_library": plan["copy_library"],
        "failure_label": STATE.get("failure_label"),
        "exception_type": STATE.get("exception_type"), "transport": transmitted,
        "root_acceptance": "PENDING_ORIGINAL_TERMINAL_CUSTODY_AND_INDEPENDENT_INTAKE"}
    save("FINAL_JOB_LOG_RECEIPT.json", receipt)
    raw = (json.dumps(receipt, sort_keys=True, separators=(",", ":")) + "\n").encode()
    print("D13_CELL_FINAL_RECEIPT " + raw.decode().rstrip("\n"), flush=True)
    print("D13_CELL_TRANSPORT_COMPLETE " + json.dumps(
        {"receipt_sha256": digest_bytes(raw), "receipt_bytes": len(raw),
         "artifact_receipt_identity": identity(OUT/"FINAL_JOB_LOG_RECEIPT.json")},
        separators=(",", ":")), flush=True)


def main():
    global TOKEN
    check(len(sys.argv) == 2, "PLAN_ARGUMENT")
    check(not BASE.exists(), "FRESH_RUN_DIRECTORY")
    OUT.mkdir(parents=True)
    persist()
    plan_path = Path(sys.argv[1])
    raw_plan = plan_path.read_bytes()
    check(digest_bytes(raw_plan) == os.environ["P196_PLAN_SHA256"], "PLAN_HASH")
    plan = json.loads(raw_plan)
    immutable_write(OUT / "PLAN.json", raw_plan)
    immutable_write(OUT / "controller.py", Path(__file__).read_bytes())
    prepared = []
    passed = []
    restored = []
    tools = None
    manifest = None
    current = None
    try:
        validate_context(plan)
        for index, target in enumerate(plan["targets"]):
            STATE["targets"][index].update(
                source=target["source"], audit=target["audit"],
                endpoints=target["endpoints"], requires_passed_targets=target["requires_passed_targets"])
        persist()
        prepared, providers, restored = restore_inputs(plan)
        lean, checker, tools, manifest = download_runtime(plan)
        TOKEN = ""
        sysroot = lean.parent.parent
        STATE["sysroot"] = str(sysroot)
        env = clean_env({"LEAN_SYSROOT": str(sysroot),
                         "LD_LIBRARY_PATH": str(sysroot / "lib/lean") + ":" + str(sysroot / "lib"),
                         "LEAN_PATH": str(providers) + ":" + str(sysroot / "lib/lean"),
                         "PATH": str(lean.parent) + ":/usr/bin:/bin"})
        STATE["status"] = "PREPARED_EXACT_511_PAIRS_NO_TARGET_NATIVE_YET"
        persist()
        for index, item in enumerate(prepared):
            current = index
            target = item["target"]
            row = STATE["targets"][index]
            check(len(passed) == index and
                  all(STATE["targets"][prior]["status"] ==
                      "PASS_STRICT_REPLAY_FULL_IMPORTED_AUDIT"
                      for prior in target["requires_passed_targets"]),
                  "ALL_PRECEDING_TARGET_GATES_REQUIRED")
            module = target["module"]
            obj = providers / (module.replace(".", "/") + ".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            check(not obj.exists(), "NEW_TARGET_OBJECT_ABSENT")
            chain_integrity(tools, manifest, restored, plan, prepared, passed, index)
            prefix = "targets/" + str(index).zfill(2) + "/"
            row["status"] = "STRICT_REQUEST_PENDING"
            STATE["status"] = "TARGET_" + str(index) + "_IN_PROGRESS"
            persist()
            stage(prefix + "strict-compile",
                  [str(lean), "-j1", "-s131072", "-DwarningAsError=true",
                   "-o", str(obj), module.replace(".", "/") + ".lean"],
                  BASE / "source", env, "target_" + str(index) + "_compile")
            check(obj.is_file() and not obj.is_symlink(), "COMPILED_OBJECT_MISSING")
            produced = identity(obj)
            row.update(status="STRICT_PASS_REPLAY_PENDING", object=produced)
            persist()
            stage(prefix + "official-same-object-replay",
                  [str(checker), "-v", module], BASE / "source", env,
                  "target_" + str(index) + "_replay")
            check(identity(obj) == produced, "REPLAY_OBJECT_CHANGED")
            row["status"] = "REPLAY_PASS_FULL_AUDIT_PENDING"
            persist()
            log = stage(prefix + "full-imported-caller-axiom-audit",
                        [str(lean), "-j1", "-s131072", "-DwarningAsError=true", str(item["audit"])],
                        BASE / "source", env, "target_" + str(index) + "_audit")
            output = log.read_text()
            parsed = []
            for match in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output):
                parsed.append((match.group(1),
                               {x.strip() for x in match.group(2).split(",") if x.strip()}))
            for match in re.finditer(r"'([^']+)' does not depend on any axioms", output):
                parsed.append((match.group(1), set()))
            expected = target["endpoints"]
            check(len(parsed) == len(expected) and
                  len({name for name, axioms in parsed}) == len(expected) and
                  {name for name, axioms in parsed} == set(expected),
                  "FULL_AUDIT_EXACT_ENDPOINT_SET")
            allowed = {"propext", "Classical.choice", "Quot.sound"}
            check(all(axioms <= allowed for name, axioms in parsed) and
                  all(not axioms for name, axioms in parsed
                      if name in target["axiom_free_endpoints"]),
                  "FULL_AUDIT_ALLOWED_AXIOMS")
            target_view = dict(plan)
            target_view["target"] = target
            integrity(tools, manifest, restored, target_view, item["source"], item["audit"],
                      (obj, produced))
            # All prior produced objects remain exact while this target runs.
            for earlier in passed:
                check(identity(earlier["object_path"]) == earlier["object_identity"] and
                      identity(earlier["evidence_object"]) == earlier["object_identity"],
                      "PASSED_PREFIX_OBJECT_CHANGED")
            for checked in prepared:
                for kind in ("source", "audit"):
                    pin = checked["target"][kind]
                    check(identity(checked[kind]) ==
                          {"sha256": pin["sha256"], "bytes": pin["bytes"]},
                          "CHAIN_SELECTED_INPUT_CHANGED")
            evidence_object = item["evidence"] / "OBJECT.olean"
            immutable_write(evidence_object, obj.read_bytes())
            encoded = base64.b64encode(gzip.compress(obj.read_bytes(), mtime=0)) + b"\n"
            immutable_write(item["evidence"] / "OBJECT.olean.gz.b64", encoded)
            row.update(status="PASS_STRICT_REPLAY_FULL_IMPORTED_AUDIT",
                       endpoint_axioms={name: sorted(axioms) for name, axioms in parsed},
                       object_unchanged=True, accepted_providers_unchanged=True,
                       runtime_unchanged=True,
                       encoded_object=identity(item["evidence"] / "OBJECT.olean.gz.b64"))
            passed.append({"index": index, "object_path": obj,
                           "evidence_object": evidence_object, "object_identity": produced})
            STATE["passed_prefix_count"] = len(passed)
            persist()
        STATE["status"] = "PASS_ALL_TWO_TARGETS_STRICT_REPLAY_FULL_IMPORTED_AUDIT"
        persist()
    except BaseException as exc:
        if current is not None:
            row = STATE["targets"][current]
            if row["status"] != "PASS_STRICT_REPLAY_FULL_IMPORTED_AUDIT":
                row.update(status="FAILED_OR_INTERRUPTED_NO_ACCEPTANCE",
                           exception_type=type(exc).__name__,
                           failure_label=str(exc) if type(exc) is RuntimeError else None)
        STATE.update(status="FAILED_OR_INTERRUPTED_STOPPED_AFTER_PASSED_PREFIX",
                     exception_type=type(exc).__name__,
                     failure_label=str(exc) if type(exc) is RuntimeError else None)
        persist()
        raise
    finally:
        TOKEN = ""
        if (STATE["status"] != "PASS_ALL_TWO_TARGETS_STRICT_REPLAY_FULL_IMPORTED_AUDIT"
                and passed and tools is not None and manifest is not None):
            try:
                chain_integrity(tools, manifest, restored, plan, prepared, passed,
                                current if current is not None else 0)
                STATE["failed_run_prefix_integrity"] = "EXACT_FINAL_IDENTITIES_RETAINED"
            except BaseException as identity_error:
                STATE["failed_run_prefix_integrity"] = {
                    "status": "FINAL_IDENTITIES_UNCONFIRMED_NO_PREFIX_ADMISSION",
                    "exception_type": type(identity_error).__name__,
                    "failure_label": str(identity_error)
                        if type(identity_error) is RuntimeError else None}
                for previous in passed:
                    STATE["targets"][previous["index"]]["status"] = (
                        "GATES_PASSED_FINAL_IDENTITY_UNCONFIRMED_NO_ADMISSION")
            persist()
        for index, target in enumerate(plan.get("targets", [])):
            diagnostic = BASE / "providers/lib" / (target["module"].replace(".", "/") + ".olean")
            row = STATE["targets"][index]
            if row["status"] not in ("PASS_STRICT_REPLAY_FULL_IMPORTED_AUDIT",
                                     "GATES_PASSED_FINAL_IDENTITY_UNCONFIRMED_NO_ADMISSION") \
                    and diagnostic.is_file():
                dest = OUT / ("targets/" + str(index).zfill(2)) / "DIAGNOSTIC_OBJECT_NOT_ACCEPTED.olean"
                immutable_write(dest, diagnostic.read_bytes())
                row["diagnostic_object_not_accepted"] = identity(diagnostic)
                persist()
        copy_root = BASE / "provider-copy"
        for name in ("STATE.json", "JOURNAL.jsonl", "CARRIER_PLAN.json"):
            original = copy_root / name
            if original.is_file():
                immutable_write(OUT / "provider-copy" / name, original.read_bytes())
        old_evidence = BASE / "bootstrap-temp/p196-2fda-native162/evidence"
        old_receipt = old_evidence / "runtime.json"
        if old_receipt.is_file():
            immutable_write(OUT / "ORIGINAL_RUNTIME_RESTORE_STATE.json", old_receipt.read_bytes())
        emit_job_log(plan)
        index = []
        for path in sorted(OUT.rglob("*")):
            if path.is_file() and not path.is_symlink() and path.name != "EVIDENCE_INDEX.json":
                index.append({"path": str(path.relative_to(OUT)), **identity(path)})
        save("EVIDENCE_INDEX.json", {
            "schema": "p196.d13.ordered-two-evidence-index.v1",
            "files": index, "status": STATE["status"],
            "passed_prefix_count": STATE["passed_prefix_count"]})
        print(json.dumps({
            "status": STATE["status"], "passed_prefix_count": STATE["passed_prefix_count"],
            "target_compilations_requested": STATE["target_compilations_requested"],
            "same_object_replays_requested": STATE["same_object_replays_requested"],
            "imported_full_audits_requested": STATE["imported_full_audits_requested"]}), flush=True)


if __name__ == "__main__":
    main()

