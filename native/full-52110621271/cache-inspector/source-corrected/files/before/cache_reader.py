#!/usr/bin/env python3
"""Exact same-ref cache census DATA only; no native execution or cache mutation."""
import argparse
import base64
import binascii
import datetime as dt
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import resource
import signal
import stat
import sys
import time
import urllib.error
import urllib.request

FIXED = json.loads(r'''{"schema":"p196.full521106.cache-census.target.v1","repository":"taco-jpg/p196-algorithm","ref":"refs/heads/maintenance/subject-migration-final-b1e-j1-f16-20261226-r1","expected_parent":"7548cf9c69723f67369c7b951144b8b370163b47","producer":{"run_id":"52110621271","attempt":1,"job_id":161132528791,"controller_commit":"7548cf9c69723f67369c7b951144b8b370163b47","conclusion":"failure"},"cache_key":"p196-final-j1-progress-7f776ae618a6f3fd5f11d93c553481604bdf18fa2a2755f6937507acc4ead112-52110621271-1","marker":{"bytes":10007482,"sha256":"f5c5f2bba4ea71663b3f32598d092f18584e3e00ff5174b0dce46ab45dcb8182"},"cache_source":{"binding_sha256":"7f776ae618a6f3fd5f11d93c553481604bdf18fa2a2755f6937507acc4ead112","cache_epoch":"compiler_j1_fresh_replay_v1","candidate_commit":"b1e3256cd05f573762fefa5334cecea0c20a0251","candidate_tree":"b1699d43d2900b2fa13f8a2cc5aea71da4fae7a6","mathematical_fingerprint_sha256":"f7a68296263a5f7086193fa164dd6ff95a839fd835aa441cb62dcfdd501ce25b","tracked_fingerprint_sha256":"faac3aabee8281e5e4a225452508613420e55cc38586522530db30dee9e60611"},"source_binding":{"bytes":10619397,"git_blob":"20aa111eacedf7e6efe88b665bf84d8c20ab47f9","sha256":"7f776ae618a6f3fd5f11d93c553481604bdf18fa2a2755f6937507acc4ead112"},"runtime_key":{"checker_commit":"e11f65c651edd58d68ba260015d2bfde5102cd7f","checker_native":{"bytes":154840392,"sha256":"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"},"compiler_policy":{"checker_argv_prefix":[],"competing_thread_options":"rejected-before-native","compiler_argv_prefix":["-j1"],"policy_id":"lean419-compiler-explicit-j1-v1","runtime_preparer_sha256":"9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087","schema_version":1,"wrapper_template_sha256":"318e6a103bbbd71907e7fd4078fc8c719248b119312f6a020b82d7e4570a4554"},"lean_commit":"6caaee842e9495688c1567e78c0e68dbb96942aa","lean_native":{"bytes":8880,"sha256":"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"},"lean_version":"Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)","toolchain":"leanprover/lean4:v4.19.0"},"runtime_binding":{"checker_commit":"e11f65c651edd58d68ba260015d2bfde5102cd7f","checker_native_sha256":"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9","compiler_policy":{"checker_argv_prefix":[],"competing_thread_options":"rejected-before-native","compiler_argv_prefix":["-j1"],"policy_id":"lean419-compiler-explicit-j1-v1","runtime_preparer_sha256":"9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087","schema_version":1,"wrapper_template_sha256":"318e6a103bbbd71907e7fd4078fc8c719248b119312f6a020b82d7e4570a4554"},"lean_commit":"6caaee842e9495688c1567e78c0e68dbb96942aa","lean_native_sha256":"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023","replay_key_contract":"sha256(toolchain + olean + optional Lake trace)","schema_version":2,"toolchain":"leanprover/lean4:v4.19.0","verifier_sha256":"9df271b5403ae2cfe380c41c0556b66d90bc178ce8d15de30c782ce199748ffa"},"runtime_binding_identity":{"bytes":986,"sha256":"f77f61514c3c13e75bf61df890513254ebb391c6f046553221f7ff27831849d8","git_blob":"da56d21cf5055d216f4e370a5bfd60b118579c23"},"retained_original_data_commit":"24e0f39bc089604d477e942d129870d705eb0280","retained_original_files":{"donor-inventory.json":{"identity":{"bytes":59879,"sha256":"3c8615da326701afd5fb2bf38c16f6f17963f59a5f02c8ee5d4b67db94ff88d5","git_blob":"d3859351ac133b407497437d85f08797009f4ed9"},"original_member":null},"donor-cache-guard.json":{"identity":{"bytes":260,"sha256":"7de1e6ce56d83084b664e4654a195604d9a8873692c9fc28cfd74a8556e7d3c2","git_blob":"cec1f9991a5858050373b2e5fd48a2daf1fa21b3"},"original_member":"cache-save-guard.json"},"donor-cache-source-check.json":{"identity":{"bytes":12477,"sha256":"8da60b9ce5dfae0d00de7a3b7f1fee8af8078fa3679794fff2990df598af43ea","git_blob":"8a99ad48d6c9026986a980b77a8af84bb1d48a3e"},"original_member":"cache-source-check.json"},"donor-runtime.json":{"identity":{"bytes":15573,"sha256":"18894c8094e1214fbb5616f47e9d5d119bb886efa23f9d34d50d6f5b02b87afc","git_blob":"8d791ddd92b671c2ec8a5ced8264a4ac05334b8d"},"original_member":"runtime/runtime-preparation.json"},"donor-phase.json":{"identity":{"bytes":1890,"sha256":"5f3c591db441b0d0df29e2818becdc7f69b61202f7da32bdb3dfd7442e0caf77","git_blob":"03363c315bc3d71b1e33ad5b66001182c21c5bbc"},"original_member":"canonical-verification.json"}},"restore_paths":["repository/lean/.lake/build","repository/lean/.lake/kernel-replay-ok.json","repository/lean/.lake/p196-runtime-binding.json","repository/lean/.lake/p196-final-source-cache.json"],"custody_branch":"maintenance/full521106-cache-census-data301-f19-r1","scope":"EXACT_SAME_REF_CACHE_CENSUS_DATA_ONLY","final_marker_git_blob":null,"observed_cache_metadata":null,"observed_census":null,"native_acceptance":false,"cache_save_allowed":false,"metadata_retirement_allowed":false,"compiler_invocations":0}''')
TARGET_PIN = {"bytes":5788,"sha256":"0abd42b2b0dcb69df641b752f92e10daeb0e97d189393062bd5099592df820bb","git_blob":"0a23ab92974df633c9d7b9dee7d98670ca086a43"}
API_BASE = "https://api.github.com/repos/" + FIXED["repository"]
CONTROL_NAME = ".full521106-cache-census"
OUTPUT_NAME = "p196-full521106-cache-census"
SCOPE = "EXACT_SAME_REF_CACHE_CENSUS_DATA_ONLY"
SCHEMA = "p196.full521106.cache-census"
SMALL_LIMIT = 262_144
JSON_LIMIT = 25_165_824
EVIDENCE_LIMIT = 134_217_728
MEMORY_LIMIT = 1_073_741_824
FILE_LIMIT = 16_777_216
CENSUS_SECONDS = 200
PUBLICATION_SECONDS = 180
TEST_COUNT = 32
INTERRUPTED = None
DEADLINE = None
SOURCE_FILES = {"cache_reader.py", "cache_census.py", "cache_metadata_preflight.py",
                "test_cache_reader.py", "run_phase.py", "cache-target.json",
                "donor-inventory.json", "donor-cache-guard.json", "donor-cache-source-check.json",
                "donor-runtime.json", "donor-phase.json"}
LARGE_OUTPUTS = ("cache-marker.json", "cache-census.json", "cache-runtime-binding.json", "cache-ledger.json")
SMALL_OUTPUTS = (
    "source-validation.json", "authorization.stdout", "authorization.stderr",
    "syntax.stdout", "syntax.stderr", "tests.json", "tests.stdout", "tests.stderr", "test-exit.json",
    "cache-metadata-request.json", "cache-metadata-response.body", "cache-metadata-response.prefix",
    "cache-metadata-preflight.json", "cache-metadata-phase.json", "cache-metadata-phase.log",
    "restore-admission.json", "restore-admission.stdout", "restore-admission.stderr",
    "cache-restore-outcome.json", "cache-census-phase.json", "cache-census-phase.log",
    "census.json", "cache-diagnostics.json", "job-outcomes.json",
    "authorize-control-failure.json", "metadata-control-failure.json",
    "restore-admission-control-failure.json", "census-control-failure.json")

class Stop(Exception):
    pass

def require(condition, message):
    if not condition:
        raise Stop(message)

def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()}

def exact_identity(data, expected):
    actual = identity(data)
    require(actual == {k: expected[k] for k in ("bytes", "sha256", "git_blob")}, "body identity mismatch")
    return actual

def no_duplicates(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result

def parse_json(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=no_duplicates)

def canonical(value):
    return (json.dumps(value, sort_keys=True, ensure_ascii=True, separators=(",", ":")) + "\n").encode("ascii")

def now_text():
    return dt.datetime.now(dt.timezone.utc).isoformat().replace("+00:00", "Z")

def instant(value):
    require(isinstance(value, str) and value.endswith("Z"), "UTC timestamp required")
    return dt.datetime.fromisoformat(value[:-1] + "+00:00").timestamp()

def signal_stop(signum, frame):
    global INTERRUPTED
    INTERRUPTED = signum
    raise Stop("interrupted by signal " + str(signum))

def begin_limits(seconds):
    global DEADLINE
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY_LIMIT, MEMORY_LIMIT))
    resource.setrlimit(resource.RLIMIT_CPU, (120, 120))
    resource.setrlimit(resource.RLIMIT_FSIZE, (JSON_LIMIT + 1, JSON_LIMIT + 1))
    signal.signal(signal.SIGTERM, signal_stop)
    signal.signal(signal.SIGINT, signal_stop)
    signal.signal(signal.SIGALRM, signal_stop)
    DEADLINE = time.monotonic() + seconds
    signal.setitimer(signal.ITIMER_REAL, seconds)

def remaining(limit):
    require(DEADLINE is not None, "deadline absent")
    value = min(float(limit), DEADLINE - time.monotonic())
    require(value > 0 and INTERRUPTED is None, "deadline or interruption")
    return value

def no_symlink_path(path):
    path = Path(path)
    for current in [path, *path.parents]:
        if current.exists() or current.is_symlink():
            require(not current.is_symlink(), "symlink path rejected")
    return path

def read_file(path, limit):
    path = no_symlink_path(path)
    require(path.is_file(), "required regular file absent")
    require(stat.S_ISREG(path.stat().st_mode), "nonregular file rejected")
    require(path.stat().st_size <= limit, "file exceeds bound")
    with path.open("rb") as handle:
        raw = handle.read(limit + 1)
    require(len(raw) <= limit, "file grew beyond bound")
    return raw

def output_bytes(root):
    total = 0
    for path in root.rglob("*"):
        require(not path.is_symlink(), "output symlink rejected")
        if path.is_file():
            total += path.stat().st_size
    require(total <= EVIDENCE_LIMIT, "aggregate evidence exceeds bound")
    return total

def write_new(root, name, raw, limit=SMALL_LIMIT):
    require(re.fullmatch(r"[a-z0-9][a-z0-9_.-]*", name) is not None, "unsafe output name")
    require(len(raw) <= limit, "output exceeds bound")
    root = no_symlink_path(root)
    root.mkdir(mode=0o700, parents=True, exist_ok=True)
    require(output_bytes(root) + len(raw) <= EVIDENCE_LIMIT, "aggregate evidence exceeds bound")
    path = root / name
    descriptor = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    with os.fdopen(descriptor, "wb") as handle:
        handle.write(raw)
        handle.flush()
        os.fsync(handle.fileno())
    return identity(raw)

def append_journal(root, event, token=""):
    raw = canonical(event)
    require(not token or token.encode() not in raw, "credential in journal rejected")
    require(len(raw) <= 16_384, "journal event exceeds bound")
    path = no_symlink_path(root / "http-ledger.jsonl")
    require(output_bytes(root) + len(raw) <= EVIDENCE_LIMIT, "aggregate evidence exceeds bound")
    descriptor = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_APPEND | os.O_NOFOLLOW, 0o600)
    with os.fdopen(descriptor, "ab") as handle:
        handle.write(raw)
        handle.flush()
        os.fsync(handle.fileno())

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def decode_blob(response, expected, decoded_limit):
    require(isinstance(response, dict) and response.get("encoding") == "base64", "blob encoding")
    require(response.get("sha") == expected["git_blob"] and response.get("size") == expected["bytes"], "blob metadata")
    require(response.get("truncated", False) is False, "truncated blob")
    content = response.get("content")
    require(isinstance(content, str) and content.isascii(), "base64 text required")
    compact = content.replace("\n", "").replace("\r", "")
    require(expected["bytes"] <= decoded_limit and len(compact) == 4 * ((expected["bytes"] + 2) // 3), "encoded size")
    try:
        raw = base64.b64decode(compact, validate=True)
    except (binascii.Error, ValueError):
        raise Stop("invalid base64")
    require(len(raw) <= decoded_limit, "decoded size")
    exact_identity(raw, expected)
    return raw

class API:
    def __init__(self, root, token, authorize, opener=None):
        require(bool(token) and "\n" not in token and "\r" not in token, "API credential absent or malformed")
        self.root, self.token, self.authorize = root, token, authorize
        self.opener = opener or urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())
        self.sequence = 0

    def request(self, role, method, suffix, payload=None, cap=SMALL_LIMIT, seconds=15):
        require(re.fullmatch(r"[a-z0-9-]+", role) is not None, "HTTP role")
        require(method in ("GET", "POST"), "HTTP method")
        require(suffix.startswith("/git/") and "?" not in suffix and "#" not in suffix and "://" not in suffix, "Git API only")
        require(not any(x in suffix for x in ("/../", "//", "%")), "unsafe API suffix")
        allowed = (method == "GET" and re.fullmatch(r"/git/(?:blobs|trees|commits)/[0-9a-f]{40}", suffix)) or (
            method == "GET" and suffix == "/git/ref/heads/" + FIXED["custody_branch"]) or (
            method == "POST" and suffix in ("/git/blobs", "/git/trees", "/git/commits", "/git/refs"))
        require(bool(allowed), "unlisted Git API route")
        if method == "POST":
            self.authorize()
        encoded = None if payload is None else canonical(payload)
        require(encoded is None or len(encoded) <= JSON_LIMIT, "request JSON exceeds bound")
        self.sequence += 1
        require(self.sequence <= 48, "HTTP call count exceeds bound")
        prefix = "http-" + str(self.sequence).zfill(2) + "-" + role
        request = urllib.request.Request(API_BASE + suffix, data=encoded, method=method,
            headers={"Authorization": "Bearer " + self.token, "Accept": "application/vnd.github+json",
                     "X-GitHub-Api-Version": "2022-11-28", "Accept-Encoding": "identity",
                     "Content-Type": "application/json", "User-Agent": "p196-exact-carrier261419"})
        event = {"role": role, "method": method, "url": API_BASE + suffix, "started": now_text(),
                 "request_identity": None if encoded is None else identity(encoded), "response_status": None,
                 "response_complete": False, "response_identity": None, "error_type": None}
        response = None
        body = bytearray()
        try:
            try:
                response = self.opener.open(request, timeout=remaining(seconds))
            except urllib.error.HTTPError as exc:
                response = exc
            event["response_status"] = response.status
            require(response.headers.get("Content-Encoding", "identity").lower() == "identity", "encoded HTTP response")
            while True:
                remaining(seconds)
                block = response.read(min(65_536, cap + 1 - len(body)))
                if not block:
                    event["response_complete"] = True
                    break
                body.extend(block)
                require(len(body) <= cap, "HTTP response bound exceeded; retained prefix is incomplete")
            raw = bytes(body)
            require(self.token.encode() not in raw, "credential unexpectedly echoed in response")
            require(response.status == (201 if method == "POST" else 200), "unexpected HTTP status " + str(response.status))
            value = parse_json(raw)
            require(isinstance(value, dict), "HTTP JSON object required")
            return value
        except BaseException as exc:
            event["error_type"] = type(exc).__name__
            raise
        finally:
            if response is not None:
                response.close()
            raw = bytes(body)
            event["response_identity"] = identity(raw)
            event["finished"] = now_text()
            if self.token.encode() in raw:
                event["response_withheld"] = "credential echoed; no body persisted"
            else:
                event["response_file"] = prefix + ".json"
                write_new(self.root, prefix + ".json", raw, cap + 1)
            append_journal(self.root, event, self.token)

def receipt_error(exc, token=""):
    message = str(exc)
    if token:
        message = message.replace(token, "[credential withheld]")
    return {"type": type(exc).__name__, "message": message[:2048]}

def git_tree_identity(entries):
    records = []
    for entry in sorted(entries, key=lambda x: x["path"].encode("utf-8")):
        require(entry["mode"] == "100644" and entry["type"] == "blob", "flat blob tree only")
        require(re.fullmatch(r"[a-z0-9][a-z0-9_.-]*", entry["path"]) is not None, "flat custody filename")
        records.append(b"100644 " + entry["path"].encode("ascii") + b"\0" + bytes.fromhex(entry["sha"]))
    data = b"".join(records)
    return hashlib.sha1(b"tree " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()

def load_local(name):
    require(name in ("cache_census.py", "cache_metadata_preflight.py"), "fixed local module only")
    spec = importlib.util.spec_from_file_location(name[:-3], Path(__file__).resolve().parent / name)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def validate_context(env, event):
    require(env.get("GITHUB_REPOSITORY") == FIXED["repository"], "wrong repository")
    require(env.get("GITHUB_EVENT_NAME") == "push" and env.get("GITHUB_ACTIONS") == "true", "Actions push only")
    require(env.get("GITHUB_REF") == FIXED["ref"], "same producer ref required")
    require(env.get("GITHUB_RUN_ATTEMPT") == "1", "first attempt only")
    require(re.fullmatch(r"[1-9][0-9]*", env.get("GITHUB_RUN_ID", "")) is not None, "run id")
    require(re.fullmatch(r"[0-9a-f]{40}", env.get("GITHUB_SHA", "")) is not None, "controller commit")
    require(env["GITHUB_SHA"] != FIXED["expected_parent"] and env["GITHUB_RUN_ID"] != FIXED["producer"]["run_id"],
            "new distinct DATA controller and run required")
    require(event.get("ref") == FIXED["ref"] and event.get("after") == env["GITHUB_SHA"], "event identity")
    require(event.get("before") == FIXED["expected_parent"] and event.get("created") is False,
            "exact existing-ref expected-head transition required")
    require(event.get("deleted") is False and event.get("forced") is False, "forced or deleted push")
    return {k: env[k] for k in ("GITHUB_REPOSITORY", "GITHUB_REF", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")}

def fixed_subject(manifest_pin, source_pin):
    return {"source_manifest": manifest_pin, "source_approval": source_pin,
            "target": TARGET_PIN, "repository": FIXED["repository"], "ref": FIXED["ref"],
            "expected_parent": FIXED["expected_parent"], "cache_key": FIXED["cache_key"],
            "marker": FIXED["marker"], "restore_paths": FIXED["restore_paths"],
            "custody_branch": FIXED["custody_branch"], "scope": SCOPE,
            "native_acceptance": False, "cache_save_allowed": False, "metadata_retirement_allowed": False}

def validate_approvals(docs, pins, manifest_pin, actor_id, timestamp):
    source, approved, authority, lease = (docs[x] for x in ("source", "input", "authority", "lease"))
    require(source["schema"] == SCHEMA + ".source-approval.v1"
            and source["status"] == "APPROVED_SOURCE_ONLY" and source["issuer_agent"] == 301
            and source["actual_complete_source_read"] is True, "SOURCE approval")
    require(source["subject"] == {"source_manifest": manifest_pin, "scope": SCOPE}, "SOURCE subject")
    require(approved["schema"] == SCHEMA + ".input-approval.v1"
            and approved["status"] == "APPROVED_EXACT_CACHE_CENSUS_INPUT"
            and approved["issuer_agent"] == 301, "INPUT approval")
    require(approved["subject"] == fixed_subject(manifest_pin, pins["source"]), "INPUT subject")
    require(approved["safe_to_publish_selected_cache_metadata"] is True
            and approved["retained_originals"] == FIXED["retained_original_files"], "exact retained inputs and publication admission")
    require(str(approved["github_actor_id"]) == actor_id == "128518157", "approved actor")
    require(authority["schema"] == SCHEMA + ".authority.v1"
            and authority["status"] == "AUTHORIZED_SINGLE_ATTEMPT"
            and authority["issuer_agent"] == 301 and authority["transport_fence"] == 19, "authority identity")
    require(authority["source_approval"] == pins["source"] and authority["input_approval"] == pins["input"]
            and authority["lease"] == pins["lease"] and authority["original_lease"] == pins["lease_original"],
            "authority pins")
    require(authority["subject"] == fixed_subject(manifest_pin, pins["source"]), "authority subject")
    require(authority["max_runs"] == 1 and authority["max_attempt"] == 1, "one-run authority")
    require(lease["schema"] == "p196.root.transport-lease-evidence.v1"
            and lease["agent_id"] == 301 and lease["fence"] == 19
            and lease["task"] == authority["transport_task"], "genuine lease binding")
    require(lease["original_evidence"] == pins["lease_original"], "complete original lease pin")
    issued, expires = instant(authority["issued_at"]), instant(authority["expires_at"])
    require(0 < expires - issued <= 7200 and issued <= timestamp < expires, "authority time window")
    require(instant(lease["observed_at"]) <= issued < instant(lease["expires_at"]), "lease valid at authority issue")
    return {"authority": pins["authority"], "lease": pins["lease"], "expires_at": authority["expires_at"]}

def paths():
    workspace = no_symlink_path(Path(os.environ["GITHUB_WORKSPACE"]))
    temp = no_symlink_path(Path(os.environ["RUNNER_TEMP"]))
    require(workspace.is_absolute() and temp.is_absolute() and not temp.is_relative_to(workspace),
            "separate absolute runner paths required")
    return workspace / CONTROL_NAME, temp / OUTPUT_NAME

def validate_target(control):
    target = parse_json(read_file(control / "cache-target.json", SMALL_LIMIT))
    require(target == FIXED, "fixed target data differs")
    values = {}
    for name, record in FIXED["retained_original_files"].items():
        body = read_file(control / name, SMALL_LIMIT)
        exact_identity(body, record["identity"])
        values[name] = parse_json(body)
    inventory = values["donor-inventory.json"]
    require(inventory.get("status") == "COMPLETE_ORIGINAL_ZIP_AND_ALL_OBSERVED_MEMBERS_DATA_ONLY"
            and inventory.get("regular_members") == len(inventory.get("members", [])) == 56,
            "complete retained original inventory")
    members = {}
    for record in inventory["members"]:
        require(record["path"] not in members, "duplicate original member")
        members[record["path"]] = record
    for name, record in FIXED["retained_original_files"].items():
        if record["original_member"] is not None:
            original = members.get(record["original_member"], {})
            body = original.get("complete_body", {})
            require({k: body.get(k) for k in ("bytes", "sha256", "git_blob")} == record["identity"]
                    and original.get("member_read_status") == "COMPLETE_SIZE_CRC_HASH_READBACK",
                    "retained source does not match the actual complete member")
    guard = values["donor-cache-guard.json"]
    require(guard.get("status") == "source-bound-progress-preserved"
            and guard.get("marker") == FIXED["marker"] and guard.get("main_updated") is False
            and guard.get("native_acceptance") == "not-asserted", "saved marker provenance")
    check = values["donor-cache-source-check.json"]
    require(check.get("cache_source") == FIXED["cache_source"]
            and check.get("policy_binding") == FIXED["source_binding"], "exact saved source binding")
    runtime = values["donor-runtime.json"]
    require(runtime.get("status") == "tools-prepared"
            and runtime["replay_cache"]["expected"] == FIXED["runtime_binding"]
            and {k: runtime["replay_cache"]["binding"][k] for k in ("bytes", "sha256")}
                == {k: FIXED["runtime_binding_identity"][k] for k in ("bytes", "sha256")}, "exact runtime binding")
    observed_runtime = {
        "checker_commit": runtime["checker_commit"],
        "checker_native": {k: runtime["checker_native"][k] for k in ("bytes", "sha256")},
        "compiler_policy": runtime["compiler_policy"], "lean_commit": runtime["lean_commit"],
        "lean_native": {k: runtime["lean"]["native"][k] for k in ("bytes", "sha256")},
        "lean_version": runtime["lean"]["version"], "toolchain": runtime["toolchain"]}
    require(observed_runtime == FIXED["runtime_key"], "actual compiler/checker metadata differs")
    phase = values["donor-phase.json"]
    require(phase.get("status") == "timed-out" and phase.get("returncode") == -9
            and phase.get("runner_exit_code") == 124 and phase.get("timeout_seconds") == 18480
            and phase.get("interruption_signal") is None, "original failed phase must remain failed")
    require(phase["run"]["GITHUB_SHA"] == FIXED["producer"]["controller_commit"]
            and phase["run"]["GITHUB_RUN_ID"] == FIXED["producer"]["run_id"]
            and phase["run"]["GITHUB_RUN_ATTEMPT"] == "1", "failed producer identity")
    return {name: item["identity"] for name, item in FIXED["retained_original_files"].items()}

def controls(control, root):
    expected_manifest = parse_json(os.environ["P196_SOURCE_MANIFEST"].encode("ascii"))
    expected_binding = parse_json(os.environ["P196_BINDING"].encode("ascii"))
    manifest_raw = read_file(control / "source-manifest.json", SMALL_LIMIT)
    binding_raw = read_file(control / "binding.json", SMALL_LIMIT)
    exact_identity(manifest_raw, expected_manifest)
    exact_identity(binding_raw, expected_binding)
    manifest, binding = parse_json(manifest_raw), parse_json(binding_raw)
    require(manifest["schema"] == SCHEMA + ".source-manifest.v1", "manifest schema")
    require(binding["schema"] == SCHEMA + ".binding.v1" and binding["source_manifest"] == expected_manifest,
            "binding schema or manifest")
    require(set(manifest["files"]) == SOURCE_FILES, "exact executable and fixed-data set")
    for name, pin in manifest["files"].items():
        exact_identity(read_file(control / name, SMALL_LIMIT), pin)
    require(manifest["files"]["cache-target.json"] == TARGET_PIN, "fixed target pin")
    original_pins = validate_target(control)
    require(set(binding) == {"schema", "source_manifest", "source", "input", "authority", "lease", "lease_original"},
            "exact binding fields")
    pins = {name: binding[name] for name in ("source", "input", "authority", "lease", "lease_original")}
    docs = {}
    for name, pin in pins.items():
        raw = read_file(control / (name + ".json"), SMALL_LIMIT)
        exact_identity(raw, pin)
        docs[name] = parse_json(raw)
    event = parse_json(read_file(Path(os.environ["GITHUB_EVENT_PATH"]), 1_048_576))
    context = validate_context(os.environ, event)
    approval = validate_approvals(docs, pins, expected_manifest, os.environ.get("GITHUB_ACTOR_ID", ""), time.time())
    return {"schema": SCHEMA + ".source-validation.v1", "status": "APPROVED_CONTROLS_AND_EXPECTED_HEAD",
            "manifest": expected_manifest, "binding": expected_binding, "controls": manifest["files"],
            "approvals": pins, "context": context, "authority": approval, "retained_originals": original_pins,
            "validated_at": now_text(), "native_acceptance": False}

def tests_passed(root):
    summary = parse_json(read_file(root / "tests.json", SMALL_LIMIT))
    exit_record = parse_json(read_file(root / "test-exit.json", SMALL_LIMIT))
    require(summary["schema"] == SCHEMA + ".tests.v1"
            and summary["tests_run"] == TEST_COUNT and summary["successful"] is True
            and summary["failures"] == 0 and summary["errors"] == 0 and summary["skipped"] == 0
            and len(summary["test_names"]) == TEST_COUNT == len(set(summary["test_names"])),
            "finite synthetic tests not passed")
    require(exit_record["command"] == "tests" and exit_record["returncode"] == 0
            and exit_record.get("syntax_returncode") == 0, "actual syntax/test exit")
    here = Path(__file__).resolve().parent
    expected = {name: identity(read_file(here / name, SMALL_LIMIT))
                for name in ("cache_reader.py", "cache_census.py", "cache_metadata_preflight.py", "test_cache_reader.py")}
    require(summary.get("tested_sources") == expected, "tested source identities")
    return identity(read_file(root / "tests.json", SMALL_LIMIT))

def completed_phase(root, name, command):
    phase = parse_json(read_file(root / (name + ".json"), SMALL_LIMIT))
    log = read_file(root / (name + ".log"), SMALL_LIMIT)
    require(phase.get("status") == "passed" and phase.get("returncode") == 0
            and phase.get("runner_exit_code") == 0 and phase.get("interruption_signal") is None
            and phase.get("argv") == command and phase.get("argv_exact") is True, "complete exact phase failed or differs")
    require(phase.get("phase") == name, "phase role")
    require(phase["run"].get("GITHUB_SHA") == os.environ["GITHUB_SHA"]
            and phase["run"].get("GITHUB_RUN_ID") == os.environ["GITHUB_RUN_ID"]
            and phase["run"].get("GITHUB_RUN_ATTEMPT") == "1", "phase provider identity")
    expected = {"bytes": len(log), "sha256": hashlib.sha256(log).hexdigest()}
    require({k: phase["log"].get(k) for k in expected} == expected
            and phase["log"].get("finalization") == "completed"
            and phase["log"].get("file_fsync_succeeded") is True
            and phase["log"].get("stdout_forwarded_completely") is True, "complete phase log custody")
    return {"receipt": identity(read_file(root / (name + ".json"), SMALL_LIMIT)), "log": identity(log)}

def phase_command(control, command):
    return [os.path.realpath(sys.executable), "-I", "-B", str(control / "cache_reader.py"), command]

def metadata_admitted(root):
    receipt = parse_json(read_file(root / "cache-metadata-preflight.json", SMALL_LIMIT))
    body = read_file(root / "cache-metadata-response.body", 1_048_576)
    require(receipt.get("status") == "EXACT_KEY_REF_PRESENT_METADATA_ONLY"
            and receipt.get("http_status") == 200 and receipt.get("response_complete") is True
            and receipt.get("request_initiations") == 1 and receipt.get("response_retained") is True,
            "complete actual metadata request required")
    require(receipt.get("repository") == FIXED["repository"] and receipt.get("ref") == FIXED["ref"]
            and receipt.get("key") == FIXED["cache_key"], "exact metadata key/ref")
    require({k: receipt["response"][k] for k in ("bytes", "sha256", "git_blob")} == identity(body),
            "metadata response bytes")
    value = parse_json(body)
    entries = value.get("actions_caches")
    require(type(entries) is list and value.get("total_count") == len(entries) <= 100, "complete metadata census")
    matches = [entry for entry in entries if entry.get("key") == FIXED["cache_key"] and entry.get("ref") == FIXED["ref"]]
    require(bool(matches) and matches == receipt.get("matching_caches"), "exact metadata matches")
    return {"receipt": identity(read_file(root / "cache-metadata-preflight.json", SMALL_LIMIT)),
            "response": identity(body), "matching_caches": matches}

def restore_admitted(root):
    result = parse_json(read_file(root / "cache-restore-outcome.json", SMALL_LIMIT))
    require(result.get("outcome") == "success" and result.get("cache_hit") == "true"
            and result.get("matched_key") == FIXED["cache_key"]
            and result.get("ref") == FIXED["ref"]
            and result.get("controller_commit") == os.environ["GITHUB_SHA"]
            and result.get("run_id") == os.environ["GITHUB_RUN_ID"], "exact hit with no fallback required")
    require(os.environ.get("P196_RESTORED_CACHE_HIT") == "true"
            and os.environ.get("P196_RESTORED_CACHE_KEY") == FIXED["cache_key"], "actual restore outputs")
    return identity(read_file(root / "cache-restore-outcome.json", SMALL_LIMIT))

def validate_marker(raw, expected, library):
    observed = identity(raw)
    require({k: observed[k] for k in ("bytes", "sha256")} == expected["marker"],
            "exact saved marker bytes must match before parsing")
    saved = library.parse(raw)
    require(type(saved) is dict and set(saved) == {"schema_version", "source", "runtime", "contents", "native_acceptance"}
            and saved.get("schema_version") == 1 and saved.get("source") == expected["cache_source"]
            and saved.get("runtime") == expected["runtime_key"]
            and saved.get("native_acceptance") == "not-asserted; inspect original full report and final receipt",
            "marker source/runtime/no-acceptance boundary")
    return saved, observed

def inspect_cache(cache, evidence, expected, library):
    info, raw = library.read_file(cache / library.CACHE_MARKER, library.MAX_BINDING, True)
    write_new(evidence, "cache-marker.json", raw, FILE_LIMIT)
    saved, marker_pin = validate_marker(raw, expected, library)
    require(info == marker_pin, "marker complete read identity")
    census = library.cache_census(cache)
    require(saved["contents"] == census, "exact file/mode/directory census required")
    census_raw = (json.dumps(census, indent=2, sort_keys=True) + "\n").encode()
    retained = {"marker": marker_pin, "census": write_new(evidence, "cache-census.json", census_raw, FILE_LIMIT)}
    for source_name, output_name in ((library.RUNTIME_BINDING, "cache-runtime-binding.json"),
                                     (library.LEDGER, "cache-ledger.json")):
        path = cache / source_name
        if source_name not in census["files"]:
            require(not path.exists() and not path.is_symlink(), "unlisted metadata exists")
            continue
        pin, body = library.read_file(path, library.MAX_BINDING, True)
        tuple_value = {"sha256": pin["sha256"], "bytes": pin["bytes"],
                       "mode": oct(stat.S_IMODE(path.lstat().st_mode))}
        require(tuple_value == census["files"][source_name], "cache metadata changed")
        if source_name == library.RUNTIME_BINDING:
            require(pin == expected["runtime_binding_identity"]
                    and library.parse(body) == expected["runtime_binding"], "exact same-policy runtime binding")
        retained[source_name] = write_new(evidence, output_name, body, FILE_LIMIT)
    require(library.read_file(cache / library.CACHE_MARKER, library.MAX_BINDING)[0] == marker_pin
            and library.cache_census(cache) == census, "cache changed during read-only retention")
    suffixes = (".olean", ".trace", ".ilean", ".ilean.hash", ".olean.hash", ".c", ".c.hash")
    counts = {suffix: sum(name.endswith(suffix) for name in census["files"] if name.startswith("build/"))
              for suffix in suffixes}
    diagnostics = {"schema": SCHEMA + ".diagnostics.v1", "files": len(census["files"]),
                   "directories": len(census["directories"]),
                   "total_file_bytes": sum(value["bytes"] for value in census["files"].values()),
                   "suffix_counts": counts, "build_fingerprint_sha256": library.fingerprint(library.build_only(census)),
                   "ledger_present": library.LEDGER in census["files"], "completed_modules": None,
                   "fresh_kernel_replays": None, "native_acceptance": False,
                   "qualification": "Structural cache-file counts only; no module completion or theorem acceptance is inferred."}
    retained["diagnostics"] = write_new(evidence, "cache-diagnostics.json", canonical(diagnostics))
    return retained, diagnostics

def census(control, root, source):
    result = {"schema": SCHEMA + ".result.v1", "status": "FAILED", "source": source,
              "target": TARGET_PIN, "retained": None, "diagnostics": None,
              "started": now_text(), "finished": None, "error": None,
              "cache_metadata_retired": False, "cache_saved": False, "compiler_invocations": 0,
              "native_acceptance": False, "assembly_or_main_updated": False}
    try:
        tests_passed(root)
        result["metadata_phase"] = completed_phase(root, "cache-metadata-phase", phase_command(control, "metadata"))
        result["metadata"] = metadata_admitted(root)
        result["restore"] = restore_admitted(root)
        cache = Path(os.environ["GITHUB_WORKSPACE"]) / "repository/lean/.lake"
        library = load_local("cache_census.py")
        result["retained"], result["diagnostics"] = inspect_cache(cache, root, FIXED, library)
        require(INTERRUPTED is None, "interrupted")
        result["status"] = "EXACT_CACHE_CENSUS_DATA_RETAINED"
    except BaseException as exc:
        result["error"] = receipt_error(exc)
    finally:
        if INTERRUPTED is not None:
            result["status"] = "FAILED"
        result["interruption_signal"] = INTERRUPTED
        result["finished"] = now_text()
        write_new(root, "census.json", canonical(result))
        print(json.dumps({"status": result["status"], "native_acceptance": False}, sort_keys=True))
    return 0 if result["status"] == "EXACT_CACHE_CENSUS_DATA_RETAINED" else 1

def capture_capsule(root, source):
    present = {}
    for name in SMALL_OUTPUTS:
        path = root / name
        if path.exists() or path.is_symlink():
            limit = 1_048_577 if name.startswith("cache-metadata-response.") else SMALL_LIMIT
            body = read_file(path, limit)
            present[name] = {"identity": identity(body), "encoding": "base64",
                             "complete_body": base64.b64encode(body).decode("ascii")}
    capsule = {"schema": SCHEMA + ".capture-capsule.v1", "source": source,
               "records": present, "native_acceptance": False,
               "absent_roles": [name for name in SMALL_OUTPUTS if name not in present],
               "later_external_roles": ["publication.json", "cache-publication-phase.json",
                                       "cache-publication-phase.log", "actual provider terminal/artifact/ref observations"]}
    raw = canonical(capsule)
    require(len(raw) <= FILE_LIMIT, "complete capture capsule exceeds finite bound")
    write_new(root, "cache-census-capsule.json", raw, FILE_LIMIT)
    return raw

def publish(control, root, source):
    final = {"schema": SCHEMA + ".publication.v1", "status": "FAILED", "source": source,
             "created_commit": None, "created_tree": None, "created_ref": None,
             "actual_ref_readback": None, "started": now_text(), "error": None,
             "workflow_terminal": None, "final_artifact_upload": None, "native_acceptance": False}
    token = os.environ.pop("GITHUB_TOKEN", "")
    try:
        tests_passed(root)
        result_path = root / "census.json"
        result = parse_json(read_file(result_path, SMALL_LIMIT)) if result_path.exists() else None
        verified = False
        if result is not None and result.get("status") == "EXACT_CACHE_CENSUS_DATA_RETAINED":
            require(result["source"]["binding"] == source["binding"], "census binding changed")
            completed_phase(root, "cache-census-phase", phase_command(control, "census"))
            verified = True
        bodies = {}
        for name in LARGE_OUTPUTS:
            path = root / name
            if path.exists() or path.is_symlink():
                bodies[name] = read_file(path, FILE_LIMIT)
        if verified:
            required = {"cache-marker.json", "cache-census.json", "cache-runtime-binding.json"}
            if result["diagnostics"]["ledger_present"]:
                required.add("cache-ledger.json")
            require(set(bodies) == required, "complete successful cache DATA set")
            for role, name in (("marker", "cache-marker.json"), ("census", "cache-census.json"),
                               ("p196-runtime-binding.json", "cache-runtime-binding.json")):
                exact_identity(bodies[name], result["retained"][role])
            if "cache-ledger.json" in bodies:
                exact_identity(bodies["cache-ledger.json"], result["retained"]["kernel-replay-ok.json"])
        bodies["cache-census-capsule.json"] = capture_capsule(root, source)
        request = {"schema": SCHEMA + ".publication-request.v1", "source": source, "target": TARGET_PIN,
                   "census_verified": verified, "body_identities": {name: identity(body) for name, body in bodies.items()},
                   "custody_branch": FIXED["custody_branch"], "fresh_ref_create_only": True, "commit_parents": [],
                   "final_publication": None, "final_upload": None, "final_provider_job": None,
                   "native_acceptance": False, "assembly_or_main_updated": False,
                   "external_closure_required": "Root must retain actual terminal provider, upload and phase results plus exact custody ref/commit/tree. No receipt proves its own later publication or upload.",
                   "expected_artifact_name": "full520628-cache-census-" + os.environ["GITHUB_RUN_ID"] + "-1"}
        bodies["publication-request.json"] = canonical(request)
        write_new(root, "publication-request.json", bodies["publication-request.json"])
        api = API(root, token, lambda: controls(control, root))
        entries = []
        for number, (name, body) in enumerate(sorted(bodies.items()), 1):
            require(len(body) <= FILE_LIMIT and token.encode() not in body, "body bound or credential")
            pin = identity(body)
            posted = api.request("data-" + str(number).zfill(2), "POST", "/git/blobs",
                {"encoding": "base64", "content": base64.b64encode(body).decode("ascii")}, seconds=60)
            require(posted.get("sha") == pin["git_blob"], "DATA POST identity")
            got = api.request("data-read-" + str(number).zfill(2), "GET", "/git/blobs/" + pin["git_blob"],
                              cap=JSON_LIMIT, seconds=60)
            require(decode_blob(got, pin, FILE_LIMIT) == body, "complete server DATA readback")
            entries.append({"path": name, "mode": "100644", "type": "blob", "sha": pin["git_blob"]})
        expected_tree = git_tree_identity(entries)
        tree = api.request("tree-post", "POST", "/git/trees", {"tree": entries})
        require(tree.get("sha") == expected_tree, "created tree identity")
        actual_tree = api.request("tree-read", "GET", "/git/trees/" + expected_tree)
        require(actual_tree.get("truncated") is False and git_tree_identity(actual_tree["tree"]) == expected_tree, "tree raw readback")
        norm = lambda values: sorted(({k: x[k] for k in ("path", "mode", "type", "sha")} for x in values), key=lambda x: x["path"])
        require(norm(actual_tree["tree"]) == norm(entries), "tree entries")
        final["created_tree"] = expected_tree
        commit = api.request("commit-post", "POST", "/git/commits",
            {"message": "Retain exact FULL520628 cache census DATA " + os.environ["GITHUB_RUN_ID"] + "/1",
             "tree": expected_tree, "parents": []})
        commit_sha = commit.get("sha", "")
        require(re.fullmatch(r"[0-9a-f]{40}", commit_sha) is not None, "created commit identity")
        actual_commit = api.request("commit-read", "GET", "/git/commits/" + commit_sha)
        require(actual_commit.get("sha") == commit_sha and actual_commit["tree"]["sha"] == expected_tree
                and actual_commit.get("parents") == [], "orphan DATA custody commit")
        final["created_commit"] = commit_sha
        reference = "refs/heads/" + FIXED["custody_branch"]
        posted_ref = api.request("ref-post", "POST", "/git/refs", {"ref": reference, "sha": commit_sha})
        require(posted_ref.get("ref") == reference and posted_ref["object"]["sha"] == commit_sha, "fresh custody ref creation")
        final["created_ref"] = posted_ref
        actual_ref = api.request("ref-read", "GET", "/git/ref/heads/" + FIXED["custody_branch"])
        require(actual_ref.get("ref") == reference and actual_ref["object"]["sha"] == commit_sha, "fresh custody ref readback")
        final["actual_ref_readback"] = actual_ref
        require(INTERRUPTED is None, "interrupted")
        final["status"] = "CUSTODY_REF_VERIFIED" if verified else "FAILURE_CUSTODY_REF_VERIFIED"
    except BaseException as exc:
        final["error"] = receipt_error(exc, token)
    finally:
        if INTERRUPTED is not None:
            final["status"] = "FAILED"
        final["interruption_signal"] = INTERRUPTED
        final["finished"] = now_text()
        write_new(root, "publication.json", canonical(final))
        print(json.dumps({"status": final["status"], "commit": final["created_commit"],
                          "tree": final["created_tree"], "native_acceptance": False}, sort_keys=True))
    return 0 if final["status"] == "CUSTODY_REF_VERIFIED" else 1

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("authorize", "metadata", "restore-admission", "census", "publish"))
    args = parser.parse_args()
    begin_limits(CENSUS_SECONDS if args.command == "census" else PUBLICATION_SECONDS if args.command == "publish" else 45)
    control, root = paths()
    root.mkdir(mode=0o700, parents=True, exist_ok=True)
    try:
        source = controls(control, root)
        if args.command == "authorize":
            write_new(root, "source-validation.json", canonical(source))
            return 0
        tests_passed(root)
        if args.command == "metadata":
            require(instant(source["authority"]["expires_at"]) - time.time() >= 50, "metadata authority remaining time")
            os.environ["P196_EVIDENCE"] = str(root)
            return load_local("cache_metadata_preflight.py").main()
        if args.command == "restore-admission":
            metadata = metadata_admitted(root)
            cache = Path(os.environ["GITHUB_WORKSPACE"]) / "repository/lean/.lake"
            require(not cache.exists() and not cache.is_symlink(), "restore destination must be absent before the one restore")
            phase = completed_phase(root, "cache-metadata-phase", phase_command(control, "metadata"))
            require(instant(source["authority"]["expires_at"]) - time.time() >= 150, "restore authority remaining time")
            write_new(root, "restore-admission.json", canonical({"schema": SCHEMA + ".restore-admission.v1",
                      "source": source, "metadata": metadata, "phase": phase, "exact_paths": FIXED["restore_paths"],
                      "cache_key": FIXED["cache_key"], "fallback": False, "native_acceptance": False}))
            return 0
        return census(control, root, source) if args.command == "census" else publish(control, root, source)
    except BaseException as exc:
        error = {"schema": SCHEMA + ".control-failure.v1", "status": "FAILED", "command": args.command,
                 "error": receipt_error(exc, os.environ.get("GITHUB_TOKEN", "")),
                 "interruption_signal": INTERRUPTED, "recorded_at": now_text(), "native_acceptance": False}
        try:
            write_new(root, args.command + "-control-failure.json", canonical(error))
        except BaseException:
            pass
        print(json.dumps({"status": "FAILED", "command": args.command, "error_type": type(exc).__name__}), file=sys.stderr)
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
