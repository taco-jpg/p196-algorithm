#!/usr/bin/env python3
"""Exact physical migration carrier assembly. No carrier parsing or source execution."""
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

FIXED = json.loads(r'''{"repository":"taco-jpg/p196-algorithm","workflow_branch":"maintenance/physical-migration-carrier8ae565-materialize301-f25-r1","custody_branch":"maintenance/physical-migration-carrier8ae565-custody301-f25-r1","index":{"bytes":10743,"sha256":"8af837ad33c871f7b3ef14f7d4aaf0210cfa78dd7ef11850aee1c840e40f5235","git_blob":"24fbddf5f590434740dad92815162d8bbad3704e"},"whole":{"bytes":31124752,"git_blob":"8ae565f43f09be2bc77c05925cc8c7347a57ed74","sha256":"ff94246ee07fd5adcaf71c9b4f9420766f5ecf72a4017b09807481f9c111f1c2"},"parts":[{"byte_offset":0,"identity":{"bytes":2000380,"git_blob":"1f9dcece1c1d301b346684de602c746b2ae2fd30","sha256":"727e5cb257a5c3d78c2b904e8bb5071f1442c3d64d44bb454d4f8e37af6e3d25"},"part":1},{"byte_offset":2000380,"identity":{"bytes":2000000,"git_blob":"bfda93067f1692e3f01b856b1e3dcae2b9ad8cdd","sha256":"942020fa60ad257ccc40a229907c8af35f50bdaee1fa6af0beaf17c9f224d0a8"},"part":2},{"byte_offset":4000380,"identity":{"bytes":2019394,"git_blob":"0c46c2ab6b2eeb63797d11cd44ce9a08f522d580","sha256":"61f57c79953d6925bfa9b01dc27f892e702ab848b15239c03b36cfaa45eb96e7"},"part":3},{"byte_offset":6019774,"identity":{"bytes":2023514,"git_blob":"43c9ca28804b4c7dd83661e97ed84f9830c4c015","sha256":"e2b2b9e9dd4b5d3e66ca2fdbe75dfcfdbe13a0822c935f96f65ba617f4382389"},"part":4},{"byte_offset":8043288,"identity":{"bytes":2027624,"git_blob":"00c2f2f15cbf086eaea814fe8966c2d13e79142d","sha256":"54438c2fb704bfa480c874232b753906e1ed2ada177a02ffbe35d8ca620c2a8c"},"part":5},{"byte_offset":10070912,"identity":{"bytes":2025439,"git_blob":"903d2e7ad0bf5f2437f382f93cc9aee68b0edecd","sha256":"fd13c653774f61066ed42b1128a0a82392ada7560687d2773ed757c91adc4b55"},"part":6},{"byte_offset":12096351,"identity":{"bytes":2017879,"git_blob":"54c695a81b2fae1e37dfb09ce7e636c4aefdf97c","sha256":"8063dad165dbf030b4c41badf75b7a5f8b2f10365ede8ed18caf8efc8bab633d"},"part":7},{"byte_offset":14114230,"identity":{"bytes":2002354,"git_blob":"f58e87387cd2c0fabaec856bf18b19501a07b085","sha256":"bf9523384c988f369554ad0c82e32bd8eb3e8eba764f6e7557054096b46ebd74"},"part":8},{"byte_offset":16116584,"identity":{"bytes":2000000,"git_blob":"adea4241c71f28b34544a144d122f209ece6e531","sha256":"de3d7b0f387c712408523b755b8fe74f9af1c89c2db9ca3b55b49dffc5013918"},"part":9},{"byte_offset":18116584,"identity":{"bytes":2000000,"git_blob":"0a6f1bccf1bc71db21d8433c296713e555bc77fe","sha256":"839dc81718a8c791412e9654e1a2ef64aa4f5b4c560c8c4b57ed48d966ff9367"},"part":10},{"byte_offset":20116584,"identity":{"bytes":2000000,"git_blob":"c8f6778eef8cc2bacb95f91ef607d8d737cd8a88","sha256":"8e0b3c82ff30aa53b5d72066a645908183a78853c899ecb9bebc8a16a820cd32"},"part":11},{"byte_offset":22116584,"identity":{"bytes":2000000,"git_blob":"f63ecdeded439bdc537a4f556606f4feb58ba5aa","sha256":"94353d01434b6312d08ca4ae5b01247b3ca799cdf39333b148f5875ccbb462ef"},"part":12},{"byte_offset":24116584,"identity":{"bytes":2000000,"git_blob":"0c5c06219e40cd19aa491aa3069da04cc595c885","sha256":"4bd46b6084180ee75a99b64ed0e373a9df5e6fc22e2d16664451a9d700fbcbc0"},"part":13},{"byte_offset":26116584,"identity":{"bytes":2000000,"git_blob":"18353b42298f7cf082b81cbae416451cc91fd7dd","sha256":"7334d6f605bd5adbd47c4880037edf815e56814766d9d1867796d5f8b95b95f2"},"part":14},{"byte_offset":28116584,"identity":{"bytes":2000000,"git_blob":"f1becf3629985c288b54355fce058f36081243d8","sha256":"1c37c25742e84d5d6fb93f3d1daf202954ad77bdba4bdec53cd38f46f2bd2ad9"},"part":15},{"byte_offset":30116584,"identity":{"bytes":1008168,"git_blob":"5f10ee3dc51a4b50106ca2107fcac5b4e206944d","sha256":"67ba67343de696cf2e569ae7848ad071532366da9e931b37882f887eeffcfc0a"},"part":16}],"decoded_part_limit":2097152,"decoded_whole_limit":33554432,"json_response_limit":50331648}''')
API_BASE = "https://api.github.com/repos/" + FIXED["repository"]
CONTROL_NAME = ".physical-migration-carrier"
OUTPUT_NAME = "p196-migration-carrier8ae565"
INDEX_PIN = FIXED["index"]
WHOLE_PIN = FIXED["whole"]
PARTS = FIXED["parts"]
PART_LIMIT = 2_097_152
WHOLE_LIMIT = 33_554_432
PART_JSON_LIMIT = 3_145_728
JSON_LIMIT = 50_331_648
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
    require(len(observed) == 16 and offset == WHOLE_PIN["bytes"] <= WHOLE_LIMIT, "whole size or part count")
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
            and authority["issuer_agent"] == 301 and authority["transport_fence"] == 25, "authority identity")
    require(authority["source_approval"] == pins["source"] and authority["input_approval"] == pins["input"]
            and authority["lease"] == pins["lease"], "authority pins")
    require(authority["subject"] == fixed_subject(manifest_pin, pins["source"]), "authority subject")
    require(authority["max_runs"] == 1 and authority["max_attempt"] == 1, "one-run authority")
    require(lease["schema"] == "p196.root.transport-lease-evidence.v1"
            and lease["agent_id"] == 301 and lease["fence"] == 25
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
                     "Content-Type": "application/json", "User-Agent": "p196-exact-carrier8ae565"})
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
                   "expected_artifact_name": "migration-carrier8ae565-" + os.environ["GITHUB_RUN_ID"] + "-1"}
        bodies["publication-request.json"] = canonical(request)
        api = API(root, token, lambda: controls(control, root))
        entries = []
        if verified:
            entries.append({"path": "migration-carrier.json", "mode": "100644", "type": "blob", "sha": WHOLE_PIN["git_blob"]})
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
            {"message": "Retain exact physical migration carrier assembly " + os.environ["GITHUB_RUN_ID"] + "/1",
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
