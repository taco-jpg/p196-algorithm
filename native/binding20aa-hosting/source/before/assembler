#!/usr/bin/env python3
"""Exact archive139 Git-object assembly. No carrier parsing or source execution."""
import argparse
import base64
import binascii
import datetime as dt
import hashlib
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

FIXED = json.loads(r'''{"repository":"taco-jpg/p196-algorithm","workflow_branch":"maintenance/archive139-carrier261419-materialize301-f18-r1","custody_branch":"maintenance/archive139-carrier261419-custody301-f18-r1","index":{"bytes":240795,"sha256":"fa302f908d0d0fcf93089b2fc797153619acd02e998f4c4d89f4fc44cee3a49d","git_blob":"930d1f27b5e6d9b3e923d4868313b3d7c9cf57c6"},"whole":{"bytes":15698823,"sha256":"ea38e924db11ddc3536042aabb695b800661ce8f337a6fede4604d483ed04463","git_blob":"261419fd789574983e71bdc590001a15d5bae5a3"},"parts":[{"part":1,"byte_offset":0,"identity":{"bytes":1272875,"sha256":"0b69da9aff288384b45b7e041f816dcba9dac6c70ac4e49974dcf3d86f6cfdcb","git_blob":"b65808366b7a5f5d88b577dc8c97727dd53867c7"}},{"part":2,"byte_offset":1272875,"identity":{"bytes":1338291,"sha256":"5bbc07d3a6f10e95dd48891412d96895013e09facd0cbd152a28f1242910a451","git_blob":"a173945deda023a45d97aca5bb2fa87ee10e5f1b"}},{"part":3,"byte_offset":2611166,"identity":{"bytes":1435186,"sha256":"c45c147c0d55fd586f2bf39061cf80aa331864a3ba949418318917fe31444043","git_blob":"3a44008169e7a1df2f5edda4cfbc0dbaf7def47e"}},{"part":4,"byte_offset":4046352,"identity":{"bytes":1451846,"sha256":"b1fa0d125a476e5570e83cc729e5e818441fa889bef7e76508e51199ad870def","git_blob":"937c9fa44d8ec6d1868071072eb633e922c622f1"}},{"part":5,"byte_offset":5498198,"identity":{"bytes":1492660,"sha256":"d0338448d713c5a7d9a726f2fa6ee389d947368af7d7ed9af0561a0dd11994aa","git_blob":"be76fc6a201ca7266baaf4660dc7a559017a9f6e"}},{"part":6,"byte_offset":6990858,"identity":{"bytes":1232655,"sha256":"ead091daa41c89288fc87c0ff60369ae6f596166d4c7fbf3f8af3ec9bf7bbd38","git_blob":"9b121eb5b691d560e92e829213fc94b972d0e6d3"}},{"part":7,"byte_offset":8223513,"identity":{"bytes":1330841,"sha256":"ee797798ea706369ff93536ce313f3dc408d76af2a0e52a8bf0fe473581dff63","git_blob":"be26d7c8d3aefe751f61822c122e7754bd0d831c"}},{"part":8,"byte_offset":9554354,"identity":{"bytes":1408667,"sha256":"b9a311f65cacd6d6213f2445a259301248dc5266497ccc7ce77f3bd9733d3ba2","git_blob":"657e5cf0002eecdecf9c57c72ef1a470e550baa8"}},{"part":9,"byte_offset":10963021,"identity":{"bytes":1428625,"sha256":"1862240d14d66ffcf68f4aa5243fdae76e680af1fea05b66176f948548f6e17d","git_blob":"9796b8faa1c730b2d07ef5e41a398535a955cdf1"}},{"part":10,"byte_offset":12391646,"identity":{"bytes":1372857,"sha256":"e313f638a50d63177831d096550c719d4903ff11ff88e0eb949deeffa65304f4","git_blob":"1efe80e3673f54c5df523c6977583e8f1912b95d"}},{"part":11,"byte_offset":13764503,"identity":{"bytes":1234703,"sha256":"60e27f5b3dafb270abc585dd5d99b8584f1c24d9cb27520026b68aa63099dfcd","git_blob":"2de5919d858fc20f44cbde925bbca53723b03a34"}},{"part":12,"byte_offset":14999206,"identity":{"bytes":699617,"sha256":"ec999a165329b71268b2ce3fbf83db0f8f545d6a16683ed58f14c1ae79552e82","git_blob":"a735ed178a989d53028708c70aff18f159510135"}}],"decoded_part_limit":1572864,"decoded_whole_limit":16777216,"json_response_limit":25165824}''')
API_BASE = "https://api.github.com/repos/" + FIXED["repository"]
CONTROL_NAME = ".archive139-carrier"
OUTPUT_NAME = "p196-archive139-261419"
INDEX_PIN = FIXED["index"]
WHOLE_PIN = FIXED["whole"]
PARTS = FIXED["parts"]
PART_LIMIT = 1_572_864
WHOLE_LIMIT = 16_777_216
PART_JSON_LIMIT = 3_145_728
JSON_LIMIT = 25_165_824
SMALL_LIMIT = 262_144
EVIDENCE_LIMIT = 134_217_728
MEMORY_LIMIT = 1_073_741_824
ASSEMBLY_SECONDS = 480
PUBLICATION_SECONDS = 180
TEST_COUNT = 26
INTERRUPTED = None
DEADLINE = None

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

def fixed_index(index):
    require(index["whole"] == WHOLE_PIN, "wrong whole carrier")
    observed = [{"part": p["part"], "byte_offset": p["byte_offset"], "identity": p["identity"]}
                for p in index["parts"]]
    require(observed == PARTS, "part list differs from fixed source")
    offset = 0
    for number, part in enumerate(observed, 1):
        require(part["part"] == number and part["byte_offset"] == offset, "part sequence or offset")
        require(0 < part["identity"]["bytes"] <= PART_LIMIT, "part decoded bound")
        offset += part["identity"]["bytes"]
    require(len(observed) == 12 and offset == WHOLE_PIN["bytes"] <= WHOLE_LIMIT, "whole size or part count")
    return observed

def validate_context(env, event):
    require(env.get("GITHUB_REPOSITORY") == FIXED["repository"], "wrong repository")
    require(env.get("GITHUB_EVENT_NAME") == "push", "push only")
    require(env.get("GITHUB_REF") == "refs/heads/" + FIXED["workflow_branch"], "wrong controller branch")
    require(env.get("GITHUB_RUN_ATTEMPT") == "1", "first attempt only")
    require(re.fullmatch(r"[1-9][0-9]*", env.get("GITHUB_RUN_ID", "")) is not None, "run id")
    require(re.fullmatch(r"[0-9a-f]{40}", env.get("GITHUB_SHA", "")) is not None, "controller commit")
    require(event.get("ref") == env["GITHUB_REF"] and event.get("after") == env["GITHUB_SHA"], "event identity")
    require(event.get("before") == "0" * 40 and event.get("created") is True, "first branch push only")
    require(event.get("deleted") is False and event.get("forced") is False, "forced or deleted push")
    return {k: env[k] for k in ("GITHUB_REPOSITORY", "GITHUB_REF", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")}

def fixed_subject(manifest_pin, source_pin):
    return {"source_manifest": manifest_pin, "source_approval": source_pin,
            "repository": FIXED["repository"], "workflow_branch": FIXED["workflow_branch"],
            "custody_branch": FIXED["custody_branch"], "parts_index": INDEX_PIN,
            "whole": WHOLE_PIN, "ordered_parts": PARTS,
            "scope": "EXACT_DATA_ONLY_GIT_OBJECT_ASSEMBLY"}

def validate_approvals(docs, pins, manifest_pin, actor_id, timestamp):
    source, approved, authority, lease = (docs[x] for x in ("source", "input", "authority", "lease"))
    require(source["schema"] == "p196.archive139.carrier-assembler.source-approval.v1"
            and source["status"] == "APPROVED_SOURCE_ONLY" and source["issuer_agent"] == 301, "SOURCE approval")
    require(source["subject"] == {"source_manifest": manifest_pin, "scope": "EXACT_DATA_ONLY_GIT_OBJECT_ASSEMBLY"}, "SOURCE subject")
    require(approved["schema"] == "p196.archive139.carrier-assembler.input-approval.v1"
            and approved["status"] == "APPROVED_EXACT_DATA_ASSEMBLY_INPUT"
            and approved["issuer_agent"] == 301, "INPUT approval")
    require(approved["subject"] == fixed_subject(manifest_pin, pins["source"]), "INPUT subject")
    require(str(approved["github_actor_id"]) == actor_id and actor_id.isdigit(), "approved actor")
    require(authority["schema"] == "p196.archive139.carrier-assembler.authority.v1"
            and authority["status"] == "AUTHORIZED_SINGLE_ATTEMPT"
            and authority["issuer_agent"] == 301 and authority["transport_fence"] == 18, "authority identity")
    require(authority["source_approval"] == pins["source"] and authority["input_approval"] == pins["input"]
            and authority["lease"] == pins["lease"], "authority pins")
    require(authority["subject"] == fixed_subject(manifest_pin, pins["source"]), "authority subject")
    require(authority["max_runs"] == 1 and authority["max_attempt"] == 1, "one-run authority")
    require(lease["schema"] == "p196.root.transport-lease-evidence.v1"
            and lease["agent_id"] == 301 and lease["fence"] == 18
            and lease["task"] == authority["transport_task"], "genuine lease binding")
    issued, expires = instant(authority["issued_at"]), instant(authority["expires_at"])
    require(0 < expires - issued <= 7200 and issued <= timestamp < expires, "authority time window")
    require(instant(lease["observed_at"]) <= issued < instant(lease["expires_at"]), "lease valid at authority issue")
    require(lease["original_evidence"] and isinstance(lease["original_evidence"], dict), "original lease evidence required")
    return {"authority": pins["authority"], "lease": pins["lease"], "expires_at": authority["expires_at"]}

def paths():
    workspace = no_symlink_path(Path(os.environ["GITHUB_WORKSPACE"]))
    temp = no_symlink_path(Path(os.environ["RUNNER_TEMP"]))
    require(workspace.is_absolute() and temp.is_absolute(), "absolute runner paths required")
    return workspace / CONTROL_NAME, temp / OUTPUT_NAME

def controls(control, root):
    expected_manifest = parse_json(os.environ["P196_SOURCE_MANIFEST"].encode("ascii"))
    expected_binding = parse_json(os.environ["P196_BINDING"].encode("ascii"))
    manifest_raw = read_file(control / "source-manifest.json", SMALL_LIMIT)
    binding_raw = read_file(control / "binding.json", SMALL_LIMIT)
    exact_identity(manifest_raw, expected_manifest)
    exact_identity(binding_raw, expected_binding)
    manifest, binding = parse_json(manifest_raw), parse_json(binding_raw)
    require(manifest["schema"] == "p196.archive139.carrier-assembler.source-manifest.v1", "manifest schema")
    require(binding["schema"] == "p196.archive139.carrier-assembler.binding.v1", "binding schema")
    require(binding["source_manifest"] == expected_manifest, "bound manifest")
    expected_names = {"assembler.py", "test_assembler.py", "parts-index.json"}
    require(set(manifest["files"]) == expected_names, "exact source file set")
    for name, pin in manifest["files"].items():
        exact_identity(read_file(control / name, SMALL_LIMIT), pin)
    require(manifest["files"]["parts-index.json"] == INDEX_PIN, "source index pin")
    fixed_index(parse_json(read_file(control / "parts-index.json", SMALL_LIMIT)))
    pins = {name: binding[name] for name in ("source", "input", "authority", "lease")}
    docs = {}
    for name, pin in pins.items():
        raw = read_file(control / (name + ".json"), SMALL_LIMIT)
        exact_identity(raw, pin)
        docs[name] = parse_json(raw)
    event = parse_json(read_file(Path(os.environ["GITHUB_EVENT_PATH"]), 1_048_576))
    context = validate_context(os.environ, event)
    approval = validate_approvals(docs, pins, expected_manifest, os.environ.get("GITHUB_ACTOR_ID", ""), time.time())
    return {"schema": "p196.archive139.carrier-assembler.source-validation.v1",
            "status": "APPROVED_CONTROLS_AND_FIRST_PUSH", "manifest": expected_manifest,
            "binding": expected_binding, "controls": manifest["files"], "approvals": pins,
            "context": context, "authority": approval, "validated_at": now_text()}

def tests_passed(root):
    summary = parse_json(read_file(root / "tests.json", SMALL_LIMIT))
    exit_record = parse_json(read_file(root / "test-exit.json", SMALL_LIMIT))
    require(summary["schema"] == "p196.archive139.carrier-assembler.tests.v1"
            and summary["tests_run"] == TEST_COUNT and summary["successful"] is True
            and summary["failures"] == 0 and summary["errors"] == 0
            and summary["skipped"] == 0 and len(summary["test_names"]) == TEST_COUNT, "synthetic tests not passed")
    require(exit_record["command"] == "tests" and exit_record["returncode"] == 0
            and exit_record.get("syntax_returncode") == 0, "actual test exit")
    here = Path(__file__).resolve().parent
    require(summary.get("assembler_source") == identity(read_file(here / "assembler.py", SMALL_LIMIT))
            and summary.get("test_source") == identity(read_file(here / "test_assembler.py", SMALL_LIMIT)), "tested source identity")
    require(len(set(summary["test_names"])) == TEST_COUNT, "unique synthetic tests")
    return identity(read_file(root / "tests.json", SMALL_LIMIT))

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

def assemble(control, root, source):
    receipt = {"schema": "p196.archive139.carrier-assembler.assembly.v1", "status": "FAILED",
               "source": source, "whole_expected": WHOLE_PIN, "parts": [], "whole_local": None,
               "whole_post_response": None, "whole_server_readback": None,
               "started": now_text(), "error": None, "native_execution": False}
    token = os.environ.pop("GITHUB_TOKEN", "")
    try:
        tests_passed(root)
        api = API(root, token, lambda: controls(control, root))
        target = root / "whole-incomplete.bin"
        descriptor = os.open(no_symlink_path(target), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        with os.fdopen(descriptor, "wb") as handle:
            offset = 0
            for item in PARTS:
                require(offset == item["byte_offset"], "stream offset")
                response = api.request("part-" + str(item["part"]).zfill(2), "GET",
                    "/git/blobs/" + item["identity"]["git_blob"], cap=PART_JSON_LIMIT)
                raw = decode_blob(response, item["identity"], PART_LIMIT)
                write_new(root, "part-" + str(item["part"]).zfill(2) + ".bin", raw, PART_LIMIT)
                handle.write(raw)
                handle.flush()
                os.fsync(handle.fileno())
                receipt["parts"].append({"part": item["part"], "byte_offset": offset, "identity": identity(raw)})
                offset += len(raw)
                output_bytes(root)
        raw = read_file(target, WHOLE_LIMIT)
        receipt["whole_local"] = exact_identity(raw, WHOLE_PIN)
        require(receipt["parts"] == PARTS, "complete ordered parts differ")
        final_path = root / "whole-verified.json"
        require(not final_path.exists() and not final_path.is_symlink(), "whole output already exists")
        target.rename(final_path)
        response = api.request("whole-post", "POST", "/git/blobs",
            {"encoding": "base64", "content": base64.b64encode(raw).decode("ascii")}, cap=SMALL_LIMIT, seconds=60)
        require(response.get("sha") == WHOLE_PIN["git_blob"], "whole POST identity")
        receipt["whole_post_response"] = response
        returned = api.request("whole-readback", "GET", "/git/blobs/" + WHOLE_PIN["git_blob"], cap=JSON_LIMIT, seconds=60)
        complete = decode_blob(returned, WHOLE_PIN, WHOLE_LIMIT)
        require(complete == raw, "whole literal server readback differs")
        receipt["whole_server_readback"] = identity(complete)
        require(INTERRUPTED is None, "interrupted")
        receipt["status"] = "WHOLE_OBJECT_VERIFIED"
    except BaseException as exc:
        receipt["status"] = "FAILED"
        receipt["error"] = receipt_error(exc, token)
    finally:
        if INTERRUPTED is not None:
            receipt["status"] = "FAILED"
        receipt["interruption_signal"] = INTERRUPTED
        receipt["finished"] = now_text()
        write_new(root, "assembly.json", canonical(receipt))
    return 0 if receipt["status"] == "WHOLE_OBJECT_VERIFIED" else 1

def publish(control, root, source):
    final = {"schema": "p196.archive139.carrier-assembler.publication.v1", "status": "FAILED",
             "source": source, "created_commit": None, "created_tree": None, "created_ref": None,
             "actual_ref_readback": None, "started": now_text(), "error": None,
             "workflow_terminal": None, "final_artifact_upload": None}
    token = os.environ.pop("GITHUB_TOKEN", "")
    try:
        tests_passed(root)
        assembly = parse_json(read_file(root / "assembly.json", SMALL_LIMIT))
        assembly_exit = parse_json(read_file(root / "assembly-exit.json", SMALL_LIMIT))
        require(assembly["source"]["binding"] == source["binding"], "assembly binding changed")
        require(assembly_exit.get("command") == "assemble", "actual assembly exit role")
        verified = assembly["status"] == "WHOLE_OBJECT_VERIFIED" and assembly_exit["returncode"] == 0
        if verified:
            require(assembly["whole_server_readback"] == WHOLE_PIN, "whole readback receipt")
            exact_identity(read_file(root / "whole-verified.json", WHOLE_LIMIT), WHOLE_PIN)
        names = ["source-validation.json", "tests.json", "tests.stdout", "tests.stderr", "test-exit.json",
                 "assembly.json", "assembly.stdout", "assembly.stderr", "assembly-exit.json"]
        bodies = {name: read_file(root / name, SMALL_LIMIT) for name in names}
        bodies["assembly-http-ledger.jsonl"] = read_file(root / "http-ledger.jsonl", SMALL_LIMIT)
        request = {"schema": "p196.archive139.carrier-assembler.publication-request.v1",
                   "source": source, "whole_verified": verified, "whole": WHOLE_PIN if verified else None,
                   "custody_branch": FIXED["custody_branch"], "fresh_ref_create_only": True,
                   "commit_parents": [], "assembly_exit": assembly_exit,
                   "final_publication": None, "final_upload": None, "final_provider_job": None,
                   "external_closure_required": "Root must read actual terminal provider status, final upload outcome and exact fresh ref/commit/tree. No receipt claims its own later publication or upload.",
                   "expected_artifact_name": "archive139-carrier261419-" + os.environ["GITHUB_RUN_ID"] + "-1"}
        bodies["publication-request.json"] = canonical(request)
        api = API(root, token, lambda: controls(control, root))
        entries = []
        if verified:
            entries.append({"path": "archive139-carrier.json", "mode": "100644", "type": "blob", "sha": WHOLE_PIN["git_blob"]})
        for number, (name, body) in enumerate(sorted(bodies.items()), 1):
            require(len(body) <= SMALL_LIMIT and token.encode() not in body, "custody body bound or credential")
            pin = identity(body)
            posted = api.request("receipt-" + str(number).zfill(2), "POST", "/git/blobs",
                {"encoding": "base64", "content": base64.b64encode(body).decode("ascii")})
            require(posted.get("sha") == pin["git_blob"], "receipt POST identity")
            got = api.request("receipt-read-" + str(number).zfill(2), "GET", "/git/blobs/" + pin["git_blob"], cap=524_288)
            require(decode_blob(got, pin, SMALL_LIMIT) == body, "receipt server readback")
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
            {"message": "Retain exact archive139 carrier assembly " + os.environ["GITHUB_RUN_ID"] + "/1",
             "tree": expected_tree, "parents": []})
        commit_sha = commit.get("sha", "")
        require(re.fullmatch(r"[0-9a-f]{40}", commit_sha) is not None, "created commit identity")
        actual_commit = api.request("commit-read", "GET", "/git/commits/" + commit_sha)
        require(actual_commit.get("sha") == commit_sha and actual_commit["tree"]["sha"] == expected_tree
                and actual_commit.get("parents") == [], "orphan custody commit")
        final["created_commit"] = commit_sha
        reference = "refs/heads/" + FIXED["custody_branch"]
        posted_ref = api.request("ref-post", "POST", "/git/refs", {"ref": reference, "sha": commit_sha})
        require(posted_ref.get("ref") == reference and posted_ref["object"]["sha"] == commit_sha, "fresh ref creation")
        final["created_ref"] = posted_ref
        actual_ref = api.request("ref-read", "GET", "/git/ref/heads/" + FIXED["custody_branch"])
        require(actual_ref.get("ref") == reference and actual_ref["object"]["sha"] == commit_sha, "fresh ref readback")
        final["actual_ref_readback"] = actual_ref
        require(INTERRUPTED is None, "interrupted")
        final["status"] = "CUSTODY_REF_VERIFIED" if verified else "FAILURE_CUSTODY_REF_VERIFIED"
    except BaseException as exc:
        final["status"] = "FAILED"
        final["error"] = receipt_error(exc, token)
    finally:
        if INTERRUPTED is not None:
            final["status"] = "FAILED"
        final["interruption_signal"] = INTERRUPTED
        final["finished"] = now_text()
        write_new(root, "publication.json", canonical(final))
        print(json.dumps({"status": final["status"], "commit": final["created_commit"],
                          "tree": final["created_tree"], "branch": FIXED["custody_branch"]}, sort_keys=True))
    return 0 if final["status"] == "CUSTODY_REF_VERIFIED" else 1

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("authorize", "assemble", "publish"))
    args = parser.parse_args()
    begin_limits(30 if args.command == "authorize" else ASSEMBLY_SECONDS if args.command == "assemble" else PUBLICATION_SECONDS)
    control, root = paths()
    root.mkdir(mode=0o700, parents=True, exist_ok=True)
    try:
        source = controls(control, root)
        if args.command == "authorize":
            require(INTERRUPTED is None, "interrupted")
            write_new(root, "source-validation.json", canonical(source))
            return 0
        return assemble(control, root, source) if args.command == "assemble" else publish(control, root, source)
    except BaseException as exc:
        error = {"schema": "p196.archive139.carrier-assembler.control-failure.v1", "status": "FAILED",
                 "command": args.command, "error": receipt_error(exc, os.environ.get("GITHUB_TOKEN", "")),
                 "interruption_signal": INTERRUPTED, "recorded_at": now_text()}
        try:
            write_new(root, args.command + "-control-failure.json", canonical(error))
        except BaseException:
            pass
        print(json.dumps({"status": "FAILED", "command": args.command, "error_type": type(exc).__name__}), file=sys.stderr)
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
