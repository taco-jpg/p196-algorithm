#!/usr/bin/env python3
"""Original-zero-entry recovery for the unchanged D phase32/34/36 and phase38/44 sources. SOURCE_ONLY_REVIEW_REQUIRED.

No accepted provider is compiled or replayed. No source-specific entry is created
for a blocked target. This program is inert until Root freezes its manifest and
launches the reviewed Node action; authoring this file performs no runtime action.
"""
import base64
import gzip
import datetime
import email.utils
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import subprocess
import sys
import tarfile
import time
import urllib.error
import urllib.request
import zipfile

REPO = "taco-jpg/p196-algorithm"
API = "https://api.github.com/repos/" + REPO
MANIFEST_PATH = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else Path(__file__).with_name("MANIFEST.json")
M = json.loads(MANIFEST_PATH.read_text())
PREFIX = "research/checkpoints/ffba-left-tail-verified52/root361-d-phase32-partition-recovery01"
BRANCH = "main"
RUN = os.environ["GITHUB_RUN_ID"]
HEAD = os.environ["GITHUB_SHA"]
TOKEN = os.environ["GITHUB_TOKEN"]
ROOT = Path(os.environ["RUNNER_TEMP"]) / ("ffba-d-phase32-recovery-" + RUN)
EVIDENCE = ROOT / "evidence"
CONTEXT = ROOT / "context"
PACKAGES = ROOT / "artifact_packages"
METADATA = ROOT / "compact_metadata"
for directory in (EVIDENCE, CONTEXT, PACKAGES, METADATA):
    directory.mkdir(parents=True, exist_ok=False)
PASS = "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
OWNER_ANCHOR = 8211901373
CLAIM_MARKER = "FFBA_D_PHASE32_PARTITION_RECOVERY_HOSTED_RESERVED"
TARGET_SOURCES = ("724f4df60e6353c19ee825aafdff7e5e7327eecb", "45d6f66befe3b0f25b0859e3f5c9baae3dd43cd1", "6a6b4d286ac67c857b594d02ddf93909d88cb357")
ACTIVATION_PATH = PREFIX + "/ACTIVATE.json"
RUNTIME_ROOT = None
CHECKER_PATH = None
CHECKER_BINARY_ID = None
STANDARD_FILES = []
CREATED_PROCESSES = {}
PINNED_RUNTIME = {
    "version": "4.19.0",
    "asset_url": "https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst",
    "lean_binary_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
}
PINNED_CHECKER = {
    "repository": "https://github.com/leanprover/lean4checker",
    "commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
    "tag": "v4.19.0",
}
PINNED_LIMITS = {"per_process_seconds": 1200, "address_space_bytes": 8589934592, "threads": 1}
UPLOADER_COMMIT = "ea165f8d65b6e75b540449e92b4886f43607fa02"
PROVIDER_PINS = {}
INITIAL_PROVIDER_MODULES = set()
TARGETS = []
CATALOG = None
PROVIDERS = None
OUTCOMES = {}
SOURCE_BYTES = {}
RECEIPT_CACHE = {}
ARTIFACT_HISTORY = []
CHECKPOINT_SEQUENCE = 0
LAST_CHECKPOINT_COMMIT = None
LAST_CHECKPOINT_TREE = None
UPLOADER = None
CURRENT_RECORD = None
CURRENT_INDEX = None
PUBLICATION_DONE = False
NETWORK_BLOCKED = None
API_REQUESTS = 0
API_WRITES = 0
REST_TREE_CACHE = {}
REST_COMMIT_CACHE = {}
REST_CREATED_COMMITS = {}
ORIGINAL_ZERO_ENTRY_VERIFIED = None
ACTIVE_PROCESS = None
STOP_SIGNAL = None
COHORT_STARTED = time.monotonic()
JOB_DEADLINE = 0
ENTRY_CUTOFF = 0
GIT_METADATA_DEADLINE = None
PUBLICATION_READY = False
SUMMARY = {
    "schema": "FFBA_D_PHASE32_PARTITION_RECOVERY_RESULT_V1",
    "run_id": RUN, "head": HEAD, "branch": BRANCH,
    "status": "PREPARING", "targets": [], "original_202_reentry": False, "accepted_provider_compiles": 0,
    "accepted_provider_replays": 0, "source_entry_claims_for_blocked_targets": 0,
    "original_layer15": "COLLECTED_ONCE_EXIT0_PASS_SUMMARY_OBJECT_RECEIPT_REVALIDATION_SEPARATE_NOT_REENTERED",
    "original_native61": "NOT_REENTERED",
    "local_refutation_does_not_establish_P196": True, "p196_impossibility_claims": 0,
}

def ident(data):
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }


def checked(data, expected, label):
    actual = ident(data)
    for k in ("bytes", "sha256", "git_blob"):
        if k in expected and actual[k] != expected[k]:
            raise RuntimeError(label + ": identity mismatch " + k)
    return actual


def write_json(name, value):
    path = EVIDENCE / name
    path.parent.mkdir(parents=True, exist_ok=True)
    data = (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()
    path.write_bytes(data)
    return ident(data)


def blob(sha):
    result = api("/git/blobs/" + sha)
    data = base64.b64decode(result["content"], validate=False)
    checked(data, {"git_blob": sha}, "Git blob")
    return data


def module_path(module, suffix):
    if not re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", module):
        raise RuntimeError("Invalid project module path")
    return CONTEXT.joinpath(*module.split(".")).with_suffix(suffix)


def limit_child():
    resource.setrlimit(resource.RLIMIT_AS, (M["limits"]["address_space_bytes"],) * 2)
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def required_run(label, argv, cwd, env, bounded=False):
    r = run_process(label, argv, cwd, env, bounded)
    if r["exit_code"] != 0:
        raise RuntimeError(label + " failed; see exact process receipt")
    return r


def literal_strings(value):
    if isinstance(value, str):
        yield value
    elif isinstance(value, dict):
        for v in value.values():
            yield from literal_strings(v)
    elif isinstance(value, list):
        for v in value:
            yield from literal_strings(v)


def audit_output(result, expected):
    reports = []
    text = result["stdout"] + "\n" + result["stderr"]
    pattern = r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for match in re.finditer(pattern, text, re.S):
        axioms = [] if match.group(2) is None else [x.strip() for x in match.group(2).split(",") if x.strip()]
        reports.append({"name": match.group(1), "axioms": axioms})
    passed = (
        result["exit_code"] == 0 and not result["wall_timeout"]
        and [r["name"] for r in reports] == expected
        and all(set(r["axioms"]) <= set(M["allowed_axioms"]) for r in reports)
    )
    return {"passed": passed, "reports": reports, "expected": expected}


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def download_public(url, destination, expected=None):
    network_allowed()
    with urllib.request.urlopen(urllib.request.Request(url, headers={
        "User-Agent": "FFBA-Root360-original-check"
    }), timeout=300) as response, destination.open("xb") as output:
        while True:
            chunk = response.read(1024 * 1024)
            if not chunk:
                break
            output.write(chunk)
    if expected:
        actual_bytes = destination.stat().st_size
        h = hashlib.sha256()
        with destination.open("rb") as inp:
            for chunk in iter(lambda: inp.read(1024 * 1024), b""):
                h.update(chunk)
        if actual_bytes != expected["bytes"] or h.hexdigest() != expected["sha256"]:
            raise RuntimeError("Downloaded immutable artifact identity mismatch")


def run_process(label, argv, cwd, env, bounded=True):
    global ACTIVE_PROCESS
    start = time.monotonic()
    intent = {
        "label": label, "argv": [str(x) for x in argv], "cwd": str(cwd),
        "status": "ABOUT_TO_CREATE_PROCESS", "wall_time": time.time(),
        "limits": M["limits"] if bounded else {"seconds": 1200},
    }
    write_json("intents/" + label + ".json", intent)
    outpath, errpath = EVIDENCE / (label + ".stdout.txt"), EVIDENCE / (label + ".stderr.txt")
    timeout = False
    with outpath.open("xb") as out, errpath.open("xb") as err:
        p = subprocess.Popen([str(x) for x in argv], cwd=cwd, env=env, stdout=out, stderr=err,
            start_new_session=True, preexec_fn=limit_child if bounded else None)
        ACTIVE_PROCESS = p
        CREATED_PROCESSES[label] = {"pid": p.pid, "process_created": True}
        intent.update({"status": "PROCESS_CREATED_RESULT_UNCOLLECTED", "pid": p.pid})
        write_json("intents/" + label + ".json", intent)
        try:
            code = p.wait(timeout=1200)
        except subprocess.TimeoutExpired:
            timeout = True
            os.killpg(p.pid, signal.SIGKILL)
            code = p.wait(timeout=30)
    ACTIVE_PROCESS = None
    result = {
        "label": label, "argv": [str(x) for x in argv], "cwd": str(cwd), "pid": p.pid,
        "exit_code": code, "wall_timeout": timeout, "elapsed_seconds": time.monotonic() - start,
        "stdout": outpath.read_text(errors="replace"), "stderr": errpath.read_text(errors="replace"),
        "stdout_identity": ident(outpath.read_bytes()), "stderr_identity": ident(errpath.read_bytes()),
        "status": "COLLECTED", "process_created": True,
    }
    write_json("processes/" + label + ".json", result)
    return result


def assert_runtime_integrity():
    if RUNTIME_ROOT is None or len(STANDARD_FILES) != 1471:
        raise RuntimeError("Runtime identity inventory is unavailable")
    check_file(RUNTIME_ROOT / "bin" / "lean",
               {"sha256": PINNED_RUNTIME["lean_binary_sha256"]}, "Pinned Lean executable")
    seen = set()
    for item in STANDARD_FILES:
        relative = item["path"]
        if not relative.startswith("lib/lean/") or not relative.endswith(".olean") or ".." in relative.split("/") or relative in seen:
            raise RuntimeError("Invalid standard object identity path")
        seen.add(relative)
        check_file(RUNTIME_ROOT / relative, item, "Pinned standard object")
    if CHECKER_BINARY_ID is not None:
        check_file(CHECKER_PATH, CHECKER_BINARY_ID, "SAME official checker executable")
    return {"standard_object_count": len(seen), "standard_catalog": M["standard_object_catalog"],
            "lean_sha256": PINNED_RUNTIME["lean_binary_sha256"],
            "checker_identity": CHECKER_BINARY_ID, "status": "EXACT"}


def setup_runtime():
    global RUNTIME_ROOT, CHECKER_PATH, CHECKER_BINARY_ID
    archive = ROOT / "lean.tar.zst"
    download_public(M["runtime"]["asset_url"], archive)
    env = clean_environment()
    required_run("runtime-extract", ["tar", "--zstd", "-xf", archive, "-C", ROOT], ROOT, env)
    runtime = ROOT / "lean-4.19.0-linux"
    RUNTIME_ROOT = runtime
    assert_runtime_integrity()
    lean = runtime / "bin" / "lean"
    checked(lean.read_bytes(), {"sha256": M["runtime"]["lean_binary_sha256"]}, "Pinned Lean binary")
    env["PATH"] = str(runtime / "bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_PATH"] = str(CONTEXT) + os.pathsep + str(runtime / "lib" / "lean")
    version = required_run("runtime-version", [lean, "--version"], CONTEXT, env)
    if "version 4.19.0" not in version["stdout"]:
        raise RuntimeError("Wrong Lean version")
    checker_dir = ROOT / "lean4checker"
    required_run("checker-clone", ["git", "clone", "--quiet", "--depth", "1", "--branch",
        M["checker"]["tag"], M["checker"]["repository"], checker_dir], ROOT, env)
    pin = required_run("checker-pin", ["git", "rev-parse", "HEAD"], checker_dir, env)
    if pin["stdout"].strip() != M["checker"]["commit"]:
        raise RuntimeError("Wrong official checker commit")
    build_env = dict(env)
    build_env.pop("LEAN_PATH", None)
    required_run("checker-build", ["lake", "build", "lean4checker"], checker_dir, build_env)
    checker = checker_dir / ".lake" / "build" / "bin" / "lean4checker"
    if not checker.is_file():
        raise RuntimeError("Official checker binary absent")
    CHECKER_PATH = checker
    CHECKER_BINARY_ID = file_identity(checker)
    write_json("runtime_identity.json", {
        "lean": ident(lean.read_bytes()), "version": version["stdout"],
        "checker": ident(checker.read_bytes()), "checker_commit": M["checker"]["commit"],
        "runtime_archive": {"bytes": archive.stat().st_size},
        "standard_object_catalog": M["standard_object_catalog"],
        "standard_objects": 1471,
    })
    return lean, checker, env



def observe_http_failure(exc):
    global NETWORK_BLOCKED
    if exc.code in (401, 403, 429) or exc.headers.get("Retry-After"):
        NETWORK_BLOCKED = {
            "transport": "rest", "http_status": exc.code, "observed_at": time.time(),
            "retry_after": exc.headers.get("Retry-After"),
            "ratelimit_reset": exc.headers.get("X-RateLimit-Reset"),
            "ratelimit_remaining": exc.headers.get("X-RateLimit-Remaining"),
            "ratelimit_limit": exc.headers.get("X-RateLimit-Limit"),
            "action": "STOP_NEW_ENTRIES_AND_NETWORK_PUBLICATION_NO_RETRY",
        }
        write_json("network_backoff.json", NETWORK_BLOCKED)

def api(path, method="GET", payload=None, timeout=120):
    global API_REQUESTS, API_WRITES
    network_allowed()
    if method not in ("GET", "POST"):
        raise RuntimeError("Only read requests and bounded create-only Git Data writes are permitted")
    if method == "GET" and payload is not None:
        raise RuntimeError("A read request cannot carry a mutation payload")
    if method == "POST" and path not in ("/git/trees", "/git/commits", "/git/refs"):
        raise RuntimeError("Repository writes are restricted to immutable Git objects and new tags")
    if API_REQUESTS >= 750 or (method == "POST" and API_WRITES >= 60):
        raise RuntimeError("Finite REST/content-write budget exhausted")
    if GIT_METADATA_DEADLINE is not None:
        remaining = GIT_METADATA_DEADLINE - time.monotonic()
        if remaining <= 0:
            raise RuntimeError("Aggregate metadata transaction deadline reached")
        timeout = min(timeout, remaining)
    body = None if payload is None else json.dumps(payload, ensure_ascii=False).encode()
    if body is not None and len(body) > 4 * 1024 * 1024:
        raise RuntimeError("Compact Git Data payload exceeds its fixed size bound")
    API_REQUESTS += 1
    sequence = API_REQUESTS
    mutation = None
    if method == "POST":
        API_WRITES += 1
        mutation = {"sequence": sequence, "method": method, "path": path,
                    "payload_identity": ident(body), "status": "ABOUT_TO_SEND_NO_RETRY",
                    "content_write_count": API_WRITES}
        write_json("rest_mutations/" + str(sequence).zfill(4) + ".json", mutation)
    headers = {"Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
               "User-Agent": "FFBA-Root361-original-check", "X-GitHub-Api-Version": "2022-11-28"}
    if body is not None:
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(API + path, data=body, method=method, headers=headers)
    try:
        with urllib.request.build_opener(NoRedirect).open(req, timeout=timeout) as response:
            status = response.status
            raw = response.read(8 * 1024 * 1024 + 1)
        if len(raw) > 8 * 1024 * 1024:
            raise RuntimeError("Git Data JSON response exceeds its fixed size bound")
        if method == "POST" and status != 201:
            raise RuntimeError("A create-only Git Data write did not return Created")
        value = json.loads(raw) if raw else None
    except urllib.error.HTTPError as exc:
        observe_http_failure(exc)
        if mutation is not None:
            mutation.update(status="HTTP_FAILURE_NO_RETRY", http_status=exc.code)
            write_json("rest_mutations/" + str(sequence).zfill(4) + ".json", mutation)
        raise
    except Exception:
        if mutation is not None:
            mutation["status"] = "OUTCOME_UNCERTAIN_NO_RETRY"
            write_json("rest_mutations/" + str(sequence).zfill(4) + ".json", mutation)
        raise
    if mutation is not None:
        mutation.update(status="CREATED_RESPONSE_COLLECTED", response_identity=ident(raw),
                        returned_sha=value.get("sha"), returned_ref=value.get("ref"))
        write_json("rest_mutations/" + str(sequence).zfill(4) + ".json", mutation)
    if GIT_METADATA_DEADLINE is not None and time.monotonic() > GIT_METADATA_DEADLINE:
        raise RuntimeError("Metadata response arrived after the aggregate deadline; no progress authorized")
    return value

def request_stop(signum, frame):
    global STOP_SIGNAL
    STOP_SIGNAL = signum
    if ACTIVE_PROCESS is not None:
        try:
            os.killpg(ACTIVE_PROCESS.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass

def live_claim():
    network_allowed()
    body = api("/issues/comments/" + str(OWNER_ANCHOR))["body"]
    if CLAIM_MARKER not in body or ident(MANIFEST_PATH.read_bytes())["git_blob"] not in body:
        raise RuntimeError("The exact live cohort reservation is no longer active")


def json_at(value, pointer):
    """Literal RFC 6901 selectors only."""
    if not isinstance(pointer, str) or (pointer and not pointer.startswith("/")):
        raise RuntimeError("Invalid literal JSON pointer")
    if not pointer:
        return value
    for component in pointer[1:].split("/"):
        if re.search(r"~(?![01])", component):
            raise RuntimeError("Invalid JSON pointer escape")
        key = component.replace("~1", "/").replace("~0", "~")
        if isinstance(value, list):
            if not re.fullmatch(r"0|[1-9][0-9]*", key):
                raise RuntimeError("Invalid array selector")
            value = value[int(key)]
        elif isinstance(value, dict):
            value = value[key]
        else:
            raise RuntimeError("JSON pointer traverses a scalar")
    return value

def pinned_json(pin, label):
    if not all(k in pin for k in ("git_blob", "bytes", "sha256")):
        raise RuntimeError(label + ": incomplete immutable pin")
    if pin["git_blob"] not in RECEIPT_CACHE:
        raw = blob(pin["git_blob"])
        checked(raw, pin, label)
        RECEIPT_CACHE[pin["git_blob"]] = (json.loads(raw), raw)
    value, raw = RECEIPT_CACHE[pin["git_blob"]]
    checked(raw, pin, label)
    return value, raw

def file_identity(path):
    count = path.stat().st_size
    sh = hashlib.sha256()
    gh = hashlib.sha1(b"blob " + str(count).encode() + b"\0")
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            sh.update(chunk)
            gh.update(chunk)
    return {"bytes": count, "sha256": sh.hexdigest(), "git_blob": gh.hexdigest()}

def check_file(path, expected, label):
    result = file_identity(path)
    for key in ("bytes", "sha256", "git_blob"):
        if key in expected and result[key] != expected[key]:
            raise RuntimeError(label + ": file identity mismatch " + key)
    return result

def clean_environment():
    env = dict(os.environ)
    for key in list(env):
        if key == "GITHUB_TOKEN" or key.startswith("ACTIONS_") or key.startswith("INPUT_"):
            env.pop(key, None)
        elif key.startswith("GIT_TRACE") or key in ("GIT_CURL_VERBOSE", "NODE_DEBUG", "RUNNER_DEBUG"):
            env.pop(key, None)
    return env


def install_provider(module, source, obj, source_expected, object_expected, imports, origin):
    si = checked(source, source_expected, module + " source")
    oi = checked(obj, object_expected, module + " object")
    if re.findall(r"^import\s+(\S+)\s*$", source.decode(), re.M) != imports:
        raise RuntimeError("Provider source import mismatch")
    sp, op = module_path(module, ".lean"), module_path(module, ".olean")
    if sp.exists() or op.exists() or module in PROVIDER_PINS:
        raise RuntimeError("Duplicate provider destination")
    sp.parent.mkdir(parents=True, exist_ok=True)
    sp.write_bytes(source)
    op.write_bytes(obj)
    PROVIDER_PINS[module] = {"source": si, "object": oi, "imports": imports, "origin": origin}
    INITIAL_PROVIDER_MODULES.add(module)
    return {"module": module, **PROVIDER_PINS[module]}

def assert_provider_integrity():
    for module, pin in PROVIDER_PINS.items():
        check_file(module_path(module, ".lean"), pin["source"], module + " source")
        check_file(module_path(module, ".olean"), pin["object"], module + " object")

def download_exact_donor(donor):
    expected = donor["outer_archive"]
    metadata = api("/actions/artifacts/" + str(donor["artifact_id"]))
    if metadata["expired"] or metadata["size_in_bytes"] != expected["bytes"]:
        raise RuntimeError("Original donor unavailable or changed")
    if metadata.get("digest") != "sha256:" + expected["sha256"]:
        raise RuntimeError("Original donor digest mismatch")
    if metadata["workflow_run"]["id"] != donor["run"] or metadata["workflow_run"]["head_sha"] != donor["head"]:
        raise RuntimeError("Original donor run/head mismatch")
    if metadata["name"] != donor["artifact_name"]:
        raise RuntimeError("Original donor name mismatch")
    write_json("donors/" + donor["donor_id"] + ".json", metadata)
    request = urllib.request.Request(
        API + "/actions/artifacts/" + str(donor["artifact_id"]) + "/zip",
        headers={"Authorization": "Bearer " + TOKEN, "User-Agent": "FFBA-Whole-C-original-check"})
    location = None
    try:
        urllib.request.build_opener(NoRedirect).open(request, timeout=120)
    except urllib.error.HTTPError as exc:
        if exc.code in (301, 302, 303, 307, 308):
            location = exc.headers.get("Location")
        else:
            observe_http_failure(exc)
            raise RuntimeError("Donor redirect HTTP " + str(exc.code))
    if not location or not location.startswith("https://"):
        raise RuntimeError("Missing secure donor redirect")
    destination = ROOT / ("donor-" + donor["donor_id"] + ".zip")
    # Never persist the signed redirect or forward the Authorization header.
    download_public(location, destination, expected)
    return destination


def unique_zip_member(archive, suffix, expected, output=None):
    if suffix.startswith("/") or ".." in suffix.split("/"):
        raise RuntimeError("Unsafe immutable archive suffix")
    matches = [i for i in archive.infolist()
               if i.filename == suffix or i.filename.endswith("/" + suffix)]
    if len(matches) != 1:
        raise RuntimeError("Archive member is absent or nonunique: " + suffix)
    item = matches[0]
    mode = (item.external_attr >> 16) & 0o170000
    if item.is_dir() or mode not in (0, 0o100000) or item.file_size != expected["bytes"]:
        raise RuntimeError("Wrong archive member type or size")
    if output is None:
        data = archive.read(item)
        checked(data, expected, "Exact selected archive member")
        return data
    with archive.open(item) as inp, output.open("xb") as out:
        shutil.copyfileobj(inp, out, 1024 * 1024)
    check_file(output, expected, "Exact inner provider archive")
    return output

def receipt_payload(descriptor):
    value, _ = pinned_json(descriptor["carrier"], "Exact payload carrier")
    data = json_at(value, descriptor["json_pointer"])
    if not isinstance(data, str):
        raise RuntimeError("Payload selector is not a string")
    if descriptor["encoding"] == "utf-8":
        return data.encode()
    if descriptor["encoding"] == "gzip-base64":
        compressed = base64.b64decode(re.sub(r"\s+", "", data), validate=True)
        return gzip.decompress(compressed)
    raise RuntimeError("Unsupported immutable payload encoding")

def identity_fields_match(actual, expected, label):
    for key in ("bytes", "sha256", "git_blob"):
        if key in expected and actual.get(key) != expected[key]:
            raise RuntimeError(label + ": literal identity differs")

def validate_old_audit(reports, names):
    if [r["name"] for r in reports] != names:
        raise RuntimeError("Original receipt ordered audit-name mismatch")
    for report in reports:
        axioms = report.get("axioms", report.get("axioms_in_reported_order"))
        if not isinstance(axioms, list) or not set(axioms) <= set(M["allowed_axioms"]):
            raise RuntimeError("Original receipt audit contains unapproved axioms")

def validate_owned_receipt(provider):
    if (provider["module"] != "P196.UniformCapLeftTailDynamics.RootEightB581DNineNineLocalCounterexample"
            or provider["source"]["git_blob"] != "be8660d7bb3790e2681bbb81923ecb5bce7ada29"
            or provider["receipt"]["git_blob"] != "8c6c59d70a8be5cd7d0e0fb14c374543db65e94b"
            or provider["compile_artifact"]["artifact_id"] != 18305133670):
        raise RuntimeError("Only the exact original be866 PASS provider is permitted")
    receipt, _ = pinned_json(provider["receipt"], "Original be866 complete PASS receipt")
    runtime, _ = pinned_json(provider["runtime_receipt"], "Original be866 runtime receipt")
    if receipt["schema"] != "FFBA_ROOT361_ORIGINAL_TARGET_V1" or receipt["module"] != provider["module"]:
        raise RuntimeError("Original PASS schema or module differs")
    if (receipt["status"] != PASS or receipt["verification_status"] != PASS or receipt["invocations"] != 1
            or receipt["source_entry_claim_created"] is not True
            or receipt["compile_preserved_before_checker"] is not True
            or receipt["provider_source_objects_unchanged"] is not True
            or receipt["accepted_provider_compiles"] != 0 or receipt["accepted_provider_replays"] != 0):
        raise RuntimeError("Original provider lacks complete immutable three-gate PASS")
    for key, expected in (("source", provider["source"]), ("source_after", provider["source"]),
                          ("object", provider["object"]), ("input_manifest", provider["original_manifest"])):
        identity_fields_match(receipt[key], expected, "Original provider " + key)
    if receipt["imports"] != provider["imports"] or receipt["source_commit"] != provider["original_head"]:
        raise RuntimeError("Original provider imports or head differ")
    entry = receipt["original_entry"]
    if (str(entry["run_id"]) != str(provider["original_run_id"]) or entry["attempt"] != 1
            or entry["head"] != provider["original_head"]
            or entry["claim_tag"] != "evidence/ffba-original-entry-" + provider["source"]["git_blob"]):
        raise RuntimeError("Original source-entry binding differs")
    identity_fields_match(entry["source"], provider["source"], "Original claimed source")
    identity_fields_match(entry["manifest"], provider["original_manifest"], "Original claimed manifest")
    if (runtime["lean"]["sha256"] != PINNED_RUNTIME["lean_binary_sha256"]
            or runtime["checker_commit"] != PINNED_CHECKER["commit"] or runtime["standard_objects"] != 1471
            or runtime["standard_object_catalog"] != M["standard_object_catalog"]):
        raise RuntimeError("Original provider runtime/checker/standard binding differs")
    for key in ("runtime_integrity_before", "runtime_integrity_after"):
        bound = receipt[key]
        if (bound["status"] != "EXACT" or bound["standard_object_count"] != 1471
                or bound["standard_catalog"] != M["standard_object_catalog"]
                or bound["lean_sha256"] != PINNED_RUNTIME["lean_binary_sha256"]
                or bound["checker_identity"] != runtime["checker"]):
            raise RuntimeError("Original provider runtime integrity is incomplete")
    versions = receipt["object_versions"]
    if not versions or versions[0]["stage"] != "compile":
        raise RuntimeError("Original compiled object capture is absent")
    for version in versions:
        identity_fields_match(version["identity"], provider["object"], "Captured original object")
    if set(receipt["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}:
        raise RuntimeError("Original provider stages are incomplete")
    streams, outputs = {}, {}
    for key, stage in receipt["stages"].items():
        if (stage["exit_code"] != 0 or stage["wall_timeout"] or stage["status"] != "COLLECTED"
                or stage["process_created"] is not True):
            raise RuntimeError("Original provider stage failed: " + key)
        output = dict(stage)
        for stream in ("stdout", "stderr"):
            pin = stage[stream + "_identity"]
            if pin["git_blob"] not in streams:
                raw = blob(pin["git_blob"])
                checked(raw, pin, "Original stage " + stream)
                streams[pin["git_blob"]] = raw.decode()
            output[stream] = streams[pin["git_blob"]]
        outputs[key] = output
    if "replaying " + provider["module"] not in outputs["official_checker"]["stdout"]:
        raise RuntimeError("Original checker module output differs")
    for key, stage in (("inline_axiom_audit", "compile"), ("imported_axiom_audit", "imported_axiom_audit")):
        audit = receipt[key]
        actual = audit_output(outputs[stage], provider["exact_ordered_audit_names"])
        if (audit["passed"] is not True or not actual["passed"]
                or actual["reports"] != provider["recorded_audit_reports"] or audit["reports"] != actual["reports"]
                or audit["expected"] != provider["exact_ordered_audit_names"]):
            raise RuntimeError("Original ordered provider audits differ")
        validate_old_audit(actual["reports"], provider["exact_ordered_audit_names"])
    carrier, donor = receipt["compile_carrier"], provider["compile_artifact"]
    if (carrier["artifact_id"] != donor["artifact_id"] or carrier["artifact_name"] != donor["artifact_name"]
            or str(carrier["run"]) != str(donor["run"]) or carrier["head"] != donor["head"]
            or carrier["outer_archive"] != donor["outer_archive"] or carrier["package"] != donor["inner_archive"]
            or carrier["package_member"] != donor["inner_archive_member_suffix"]):
        raise RuntimeError("Original emitted-object carrier differs")
    accepted = {p["module"]: p for p in PROVIDERS["accepted_pairs"]}
    direct = entry["direct_project_providers"]
    if set(direct) != set(provider["imports"]):
        raise RuntimeError("Original direct dependency set differs")
    for module, binding in direct.items():
        current = accepted[module]
        identity_fields_match(binding["source"], current["source"], "Original dependency source")
        identity_fields_match(binding["object"], current["object"], "Original dependency object")
        if binding["imports"] != current["imports"]:
            raise RuntimeError("Original dependency imports differ")
    write_json("owned-original-pass/be866-final-receipt.json", receipt)
    write_json("owned-original-pass/be866-runtime-receipt.json", runtime)
    return receipt

def original_compile_payload(provider, receipt, archive):
    expected_names = {provider["source_member"], provider["object_member"],
                      provider["compile_receipt_member"], provider["compile_stdout_member"],
                      provider["compile_stderr_member"]}
    members = archive.getmembers()
    if len(members) != 5 or {m.name for m in members} != expected_names:
        raise RuntimeError("Original compile package member set differs")
    if any(not m.isfile() or m.name.startswith("/") or ".." in m.name.split("/") for m in members):
        raise RuntimeError("Original compile package contains a nonregular or unsafe member")
    by_name = {m.name: m for m in members}
    def read_member(name, expected=None, maximum=None):
        member = by_name[name]
        if expected is not None and member.size != expected["bytes"]:
            raise RuntimeError("Original compile member size differs: " + name)
        if maximum is not None and member.size > maximum:
            raise RuntimeError("Original compile metadata exceeds its fixed bound")
        handle = archive.extractfile(member)
        if handle is None:
            raise RuntimeError("Original compile member cannot be read")
        with handle:
            data = handle.read(member.size + 1)
        if len(data) != member.size:
            raise RuntimeError("Original compile member length differs")
        if expected is not None:
            checked(data, expected, "Original compile member " + name)
        return data
    source = read_member(provider["source_member"], provider["source"])
    obj = read_member(provider["object_member"], provider["object"])
    captured = json.loads(read_member(provider["compile_receipt_member"], maximum=262144))
    if (captured["schema"] != receipt["schema"] or captured["module"] != provider["module"]
            or captured["status"] != "COMPILE_COLLECTED_AWAITING_CHECKS" or captured["invocations"] != 1
            or captured["source_commit"] != provider["original_head"] or captured["imports"] != provider["imports"]):
        raise RuntimeError("Preserved original compile receipt differs")
    for key, expected in (("source", provider["source"]), ("source_after", provider["source"]),
                          ("object", provider["object"]), ("input_manifest", provider["original_manifest"])):
        identity_fields_match(captured[key], expected, "Original compile " + key)
    original = receipt["stages"]["compile"]
    stage = captured["stages"]["compile"]
    for key, value in original.items():
        if stage.get(key) != value:
            raise RuntimeError("Preserved compile-stage field differs: " + key)
    stdout = read_member(provider["compile_stdout_member"], original["stdout_identity"]).decode()
    stderr = read_member(provider["compile_stderr_member"], original["stderr_identity"]).decode()
    if stage.get("stdout") != stdout or stage.get("stderr") != stderr:
        raise RuntimeError("Preserved original compile streams differ")
    audit = audit_output({**original, "stdout": stdout, "stderr": stderr}, provider["exact_ordered_audit_names"])
    if (not audit["passed"] or audit["reports"] != provider["recorded_audit_reports"]
            or captured["inline_axiom_audit"] != audit):
        raise RuntimeError("Preserved original compile audit differs")
    if captured["runtime_integrity_before"] != receipt["runtime_integrity_before"]:
        raise RuntimeError("Preserved original compile runtime differs")
    checked(captured["exact_source_utf8"].encode(), provider["source"], "Original compile source text")
    write_json("owned-original-pass/be866-compile-receipt.json", captured)
    return source, obj


def hydrate_providers():
    archives = {}
    restoration = []
    try:
        for donor in PROVIDERS["donors"]:
            outer_path = download_exact_donor(donor)
            with zipfile.ZipFile(outer_path) as outer:
                if donor["kind"] == "ACTIONS_OUTER_ZIP_CONTAINING_INNER_PROVIDER_ZIP":
                    inner_path = ROOT / ("inner-" + donor["donor_id"] + ".zip")
                    unique_zip_member(outer, donor["inner_archive_member_suffix"], donor["inner_archive"], inner_path)
                    archives[donor["donor_id"]] = zipfile.ZipFile(inner_path)
                elif donor["kind"] == "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ":
                    inner_path = ROOT / ("inner-" + donor["donor_id"] + ".tar.gz")
                    unique_zip_member(outer, donor["inner_archive_member_suffix"], donor["inner_archive"], inner_path)
                    archives[donor["donor_id"]] = tarfile.open(inner_path, "r:gz")
                else:
                    raise RuntimeError("Unsupported immutable original donor")
        for provider in PROVIDERS["accepted_pairs"]:
            archive = archives[provider["donor_id"]]
            source = unique_zip_member(archive, provider["source_member_suffix"], provider["source"])
            obj = unique_zip_member(archive, provider["object_member_suffix"], provider["object"])
            restoration.append(install_provider(
                provider["module"], source, obj, provider["source"], provider["object"], provider["imports"],
                {"kind": "UNCHANGED_ACCEPTED_PAIR", "authority": provider["accepted_authority"],
                 "donor_id": provider["donor_id"], "no_compile": True, "no_replay": True}))
        for provider in PROVIDERS["compiled_proof_providers"]:
            receipt = validate_owned_receipt(provider)
            source, obj = original_compile_payload(provider, receipt, archives[provider["donor_id"]])
            restoration.append(install_provider(
                provider["module"], source, obj, provider["source"], provider["object"], provider["imports"],
                {"kind": "UNCHANGED_ORIGINAL_THREE_GATE_PASS",
                 "receipt": provider["receipt"], "runtime_receipt": provider["runtime_receipt"],
                 "literal_recorded_status": provider["recorded_status"],
                 "compile_artifact": provider["compile_artifact"],
                 "official_checker_claim": provider["official_checker_claim"],
                 "no_compile": True, "no_replay": True}))
    finally:
        for archive in archives.values():
            archive.close()
    if len(PROVIDER_PINS) != 209 or len(INITIAL_PROVIDER_MODULES) != 209:
        raise RuntimeError("Exact initial accepted209 provider context is incomplete")
    assert_provider_integrity()
    write_json("provider_context_index.json", {
        "schema": "FFBA_D_PHASE32_PARTITION_RESTORED_PROVIDER_CONTEXT_V1",
        "accepted": 209, "owned_actual_PASS": 0, "installed": restoration,
        "excluded_cache_pairs": "Every cache member outside the exact209 accepted descriptors.",
        "accepted_compiles": 0, "accepted_replays": 0,
        "owned_provider_compiles": 0, "owned_provider_replays": 0,
    })
    return restoration


def build_imported_audit(target):
    bindings = target["audit_bindings"]
    if len(bindings) != target["expected_audit_count"]:
        raise RuntimeError("Audit binding count changed")
    lines = ["import " + target["module"]]
    if any(b["declaration_visibility"] == "private" for b in bindings):
        lines += ["import Lean.Elab.Print", "import Lean.PrivateName"]
    lines.append("")
    for binding in bindings:
        user = binding["user_qualified_name"]
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", user):
            raise RuntimeError("Unsupported literal audit identifier")
        if binding["declaration_visibility"] == "private":
            construction = binding["name_construction"]
            if (construction["api"] != "Lean.mkPrivateNameCore"
                    or construction["main_module"] != target["module"]
                    or construction["private_prefix_numeric_component"] != 0
                    or construction["user_name"] != user):
                raise RuntimeError("Changed private-name construction")
            expected = "_private." + target["module"] + ".0." + user
            command = binding["imported_command_name"]
            if not re.fullmatch(r"ffbaWholeCPrivateAudit[0-9]+_[0-9]+", command):
                raise RuntimeError("Invalid private audit command")

            lines += ['macro "' + command + '" : command => do',
                      "  let id := Lean.mkIdent (Lean.mkPrivateNameCore `" + target["module"] + " `" + user + ")",
                      "  `(#print axioms $id:ident)", command, ""]
        elif binding["declaration_visibility"] == "public":
            expected = user
            lines += ["#print axioms " + expected, ""]
        else:
            raise RuntimeError("Unresolved audit visibility")
        if binding["qualified_name"] != expected:
            raise RuntimeError("Changed resolved audit name")
    text = "\n".join(lines)
    if text != target["imported_audit_source_utf8"]:
        raise RuntimeError("Imported audit differs from the reviewed literal template")
    checked(text.encode(), target["imported_audit_source_identity"], "Pinned imported audit")
    if [b["qualified_name"] for b in bindings] != target["exact_ordered_audit_names"]:
        raise RuntimeError("Resolved audit ordering changed")
    return text


class EntryBudgetReached(RuntimeError):
    pass

def configure_deadline():
    global JOB_DEADLINE, ENTRY_CUTOFF, GIT_METADATA_DEADLINE
    jobs = api("/actions/runs/" + RUN + "/attempts/1/jobs?per_page=100")
    matches = [j for j in jobs["jobs"] if j["name"] == M["workflow_job_name"]]
    if len(matches) != 1 or not matches[0].get("started_at") or matches[0]["head_sha"] != HEAD:
        raise RuntimeError("Cannot bind the actual current job start")
    start = datetime.datetime.fromisoformat(matches[0]["started_at"].replace("Z", "+00:00")).timestamp()
    if not 0 < M["cohort_budget_seconds"] <= M["job_timeout_seconds"] - 600:
        raise RuntimeError("Cohort deadline does not leave a job cleanup margin")
    JOB_DEADLINE = start + M["cohort_budget_seconds"]
    git_roundtrip = 2 * 120
    upload = M["preservation"]["transport_seconds"] + 120
    final_reserve = upload + git_roundtrip + 300 + 120 + git_roundtrip + 300
    target_reserve = 3 * 1200 + 2 * upload + 2 * git_roundtrip + 120
    ENTRY_CUTOFF = JOB_DEADLINE - target_reserve - final_reserve
    GIT_METADATA_DEADLINE = None


    write_json("deadline.json", {
        "actual_job": matches[0]["id"], "job_started_at": matches[0]["started_at"],
        "cohort_deadline_epoch": JOB_DEADLINE, "source_entry_cutoff_epoch": ENTRY_CUTOFF,
        "target_reserve_seconds": target_reserve, "final_reserve_seconds": final_reserve,
        "per_native_process_seconds": 1200, "native_git_publication_processes": 0,
        "per_metadata_transaction_seconds": 120,
    })

def require_entry_budget():
    if (STOP_SIGNAL is not None or time.time() >= ENTRY_CUTOFF
            or API_REQUESTS + 150 > 750 or API_WRITES + 14 > 60):
        raise EntryBudgetReached("No source claim: insufficient complete-target and final-preservation budget")


def preflight():
    global CATALOG, PROVIDERS, TARGETS, STANDARD_FILES
    if os.environ.get("GITHUB_EVENT_NAME") != "push":
        raise RuntimeError("Only the separately staged ACTIVATE push is permitted")
    if os.environ.get("GITHUB_RUN_ATTEMPT") != "1":
        raise RuntimeError("Only original attempt1 is permitted")
    if os.environ.get("GITHUB_REPOSITORY") != REPO or os.environ.get("GITHUB_REF_NAME") != BRANCH:
        raise RuntimeError("Wrong repository or temporary branch")
    if M["schema"] != "FFBA_D_PHASE32_PARTITION_RECOVERY_MANIFEST_V1":
        raise RuntimeError("Unexpected manifest schema")
    if M["status"] != "ROOT_FROZEN_FOR_ONE_EXECUTION":
        raise RuntimeError("Manifest is not a frozen execution authorization")
    if M["repository"] != REPO or M["branch"] != BRANCH or M["prefix"] != PREFIX:
        raise RuntimeError("Manifest control mismatch")
    if M["owner_anchor"] != OWNER_ANCHOR or M["claim_marker"] != CLAIM_MARKER:
        raise RuntimeError("Wrong whole-C ownership boundary")
    if M["runtime"] != PINNED_RUNTIME or M["checker"] != PINNED_CHECKER or M["limits"] != PINNED_LIMITS:
        raise RuntimeError("Original runtime/checker/limit semantics changed")
    if M["allowed_axioms"] != ["propext", "Classical.choice", "Quot.sound"]:
        raise RuntimeError("Changed axiom allowlist")
    checked(Path(__file__).read_bytes(), M["controller_identity"], "Reviewed controller")
    checked(Path(__file__).with_name("entry.js").read_bytes(), M["launcher_identity"], "Reviewed Node launcher")
    checked(Path(__file__).with_name("action.yml").read_bytes(), M["action_identity"], "Reviewed local action")
    if M["preservation"]["retire_owned_branch"] is not False:
        raise RuntimeError("Permanent main must never be retired by this controller")
    activation_raw = Path(__file__).with_name("ACTIVATE.json").read_bytes()
    activation = json.loads(activation_raw)
    if activation["schema"] != "FFBA_D_PHASE32_PARTITION_RECOVERY_ACTIVATE_ONLY_V1":
        raise RuntimeError("Wrong activation record")
    for key in ("manifest", "controller"):
        pin = activation[key]
        if not isinstance(pin, dict) or set(pin) != {"bytes", "sha256", "git_blob"}:
            raise RuntimeError("Activation requires a complete exact identity: " + key)
    checked(MANIFEST_PATH.read_bytes(), activation["manifest"], "Exact activated manifest")
    checked(Path(__file__).read_bytes(), activation["controller"], "Exact activated controller")
    if tuple(activation["source_git_blobs"]) != TARGET_SOURCES or activation["owner_anchor"] != OWNER_ANCHOR:
        raise RuntimeError("Wrong activated source or owner")
    if not re.fullmatch(r"[0-9a-f]{40}", activation["staging_commit"]):
        raise RuntimeError("Missing immutable staging parent")
    head_info = api("/commits/" + HEAD)
    if [p["sha"] for p in head_info["parents"]] != [activation["staging_commit"]]:
        raise RuntimeError("Activation is not the sole child of its static staging commit")
    files = head_info["files"]
    if len(files) != 1 or files[0]["filename"] != ACTIVATION_PATH or files[0]["status"] != "added" or files[0]["sha"] != ident(activation_raw)["git_blob"]:
        raise RuntimeError("Activation commit changed more than the one new ACTIVATE file")
    write_json("activation.json", {"activation": activation, "identity": ident(activation_raw), "commit": HEAD, "staging_parent": activation["staging_commit"]})
    anchor = api("/issues/comments/" + str(OWNER_ANCHOR))
    manifest_identity = ident(MANIFEST_PATH.read_bytes())
    if CLAIM_MARKER not in anchor["body"] or manifest_identity["git_blob"] not in anchor["body"]:
        raise RuntimeError("Live owner marker and exact immutable manifest claim are required")
    write_json("live_reservation.json", anchor)
    CATALOG, catalog_bytes = pinned_json(M["source_catalog"], "Exact pending catalog")
    PROVIDERS, provider_bytes = pinned_json(M["provider_catalog"], "Exact provider descriptors")
    if CATALOG["schema"] != "FFBA_D_PHASE32_PARTITION_SOURCE_CATALOG_V1":
        raise RuntimeError("Wrong catalog schema")
    TARGETS = CATALOG["sources"]
    if len(TARGETS) != 3 or [t["expected_audit_count"] for t in TARGETS] != [2, 1, 2]:
        raise RuntimeError("Wrong frozen three-source/five-audit counts")
    scopes = ["PUBLIC_THEOREM_AUDITS"] * 3
    claims = ["EXACT_ORDERED_AUDITED_THEOREMS_ONLY"] * 3
    if [t["verification_scope"] for t in TARGETS] != scopes or [t["proof_claim"] for t in TARGETS] != claims:
        raise RuntimeError("The three exact public-theorem audit scopes differ")
    accepted = PROVIDERS["accepted_pairs"]
    owned = PROVIDERS["compiled_proof_providers"]
    if len(accepted) != 209 or len(owned) != 0:
        raise RuntimeError("Wrong original accepted/actualPASS descriptor counts")
    available = {p["module"] for p in accepted + owned}
    if len(available) != 209:
        raise RuntimeError("Duplicate initial provider module")
    if (PROVIDERS["schema"] != "FFBA_D_PHASE32_PARTITION_PROVIDER_CATALOG_V1"
            or [d["artifact_id"] for d in PROVIDERS["donors"]] != [18295121708]):
        raise RuntimeError("Only the exact471 cache is permitted")
    core, _ = pinned_json(PROVIDERS["accepted_authority"], "Original accepted958 authority")
    cache, _ = pinned_json(PROVIDERS["cache_index"], "Exact471 cache member index")
    core_by_module = {r["module"]: r for r in core["pairs"]}
    cache_by_module = {r["module"]: r for r in cache["pairs"]}
    for provider in accepted:
        row = core_by_module[provider["module"]]
        if row["source_sha256"] != provider["source"]["sha256"] or row["object_sha256"] != provider["object"]["sha256"] or row["imports"] != provider["imports"]:
            raise RuntimeError("Provider differs from its original accepted tuple")
        for kind in ("source", "object"):
            identity_fields_match(cache_by_module[provider["module"]][kind], provider[kind], "Exact cached accepted " + kind)
        if provider["module"] == "P196.UniformCapLeftTailDynamics.RootEightB581Row107FourSixPhaseTen":
            raise RuntimeError("Refuted033 provider is prohibited")
    standard, _ = pinned_json(M["standard_object_catalog"], "Pinned official standard objects")
    STANDARD_FILES = standard["files"]
    if standard["file_count"] != 1471 or len(STANDARD_FILES) != 1471:
        raise RuntimeError("Pinned standard-object inventory differs")
    for provider in owned:
        validate_owned_receipt(provider)
    snapshot_values = {}
    for name, pin in M["current_snapshots"].items():
        value, raw = pinned_json(pin, "Current authority " + name)
        snapshot_values[name] = set(literal_strings(value))
    protected = set(M["never_enter_source_ids"]) | set(M["legacy_unknown_source_ids"])
    protected |= {p["source"]["git_blob"] for p in owned}
    seen_modules, seen_sources = set(available), set()
    configure_deadline()
    prepare_git_publication()
    existing_tags = existing_original_tags()
    last_order = -1
    for t in TARGETS:
        module, source = t["module"], t["source_identity"]
        module_path(module, ".lean")
        if module in seen_modules or source["git_blob"] in seen_sources:
            raise RuntimeError("Duplicate target module/source or provider shadowing")
        if t["full_topological_sequence"] <= last_order:
            raise RuntimeError("Target order is not the frozen topological order")
        last_order = t["full_topological_sequence"]
        data = t["full_source_utf8"].encode()
        checked(data, source, module)
        if t["relative_source"] != module.replace(".", "/") + ".lean":
            raise RuntimeError("Target relative path mismatch")
        if re.findall(r"^import\s+(\S+)\s*$", t["full_source_utf8"], re.M) != t["imports"]:
            raise RuntimeError("Target literal import mismatch")
        if any(i.startswith("P196.") and i not in seen_modules for i in t["imports"]):
            raise RuntimeError("Missing or later project import in exact catalog")
        directives = re.findall(r"^\s*(#print\s+axioms\s+\S+)\s*$", t["full_source_utf8"], re.M)
        if directives != [d.strip() for d in t["literal_audit_directives"]]:
            raise RuntimeError("Changed literal ordered audit directives")
        if len(directives) != t["expected_audit_count"] or len(t["exact_ordered_audit_names"]) != len(directives):
            raise RuntimeError("Audit count or qualified-name binding mismatch")
        if len(set(t["exact_ordered_audit_names"])) != len(t["exact_ordered_audit_names"]):
            raise RuntimeError("Duplicate audit endpoint")
        if source["git_blob"] in protected or any(source["git_blob"] in v or source["sha256"] in v for v in snapshot_values.values()):
            raise RuntimeError("Selected source already consumed, accepted, unknown or owned-PASS")
        if "refs/tags/evidence/ffba-original-entry-" + source["git_blob"] in existing_tags:
            raise RuntimeError("Target has an existing create-only original-entry claim")
        build_imported_audit(t)
        if re.search(r"\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b", t["full_source_utf8"]):
            raise RuntimeError("Forbidden source construct")
        if re.search(r"^\s*#(?:eval|reduce|check)\b", t["full_source_utf8"], re.M):
            raise RuntimeError("Unplanned evaluation or checking command")
        t["source"] = source
        t["source_utf8"] = t["full_source_utf8"]
        t["audits"] = t["exact_ordered_audit_names"]
        t["max_original_compiler_entries"] = 1
        SOURCE_BYTES[module] = data
        seen_modules.add(module)
        seen_sources.add(source["git_blob"])
    for p in accepted + owned:
        if any(i.startswith("P196.") and i not in available for i in p["imports"]):
            raise RuntimeError("Initial provider closure is not complete")
    if tuple(t["source"]["git_blob"] for t in TARGETS) != TARGET_SOURCES or any(t["original_catalog_sequence"] is not None for t in TARGETS):
        raise RuntimeError("The three exact fresh targets or historical scopes differ")
    seen_dependencies = set()
    initial_by_module = {p["module"]: p for p in accepted + owned}
    def visit(module):
        if not module.startswith("P196.") or module in seen_dependencies:
            return
        seen_dependencies.add(module)
        for dependency in initial_by_module[module]["imports"]:
            visit(dependency)
    for target in TARGETS:
        for dependency in target["imports"]:
            visit(dependency)
    if seen_dependencies != available:
        raise RuntimeError("The accepted209 context is not the exact target closure")
    if not all(os.environ.get(k) for k in ("ACTIONS_RUNTIME_TOKEN", "ACTIONS_RESULTS_URL", "FFBA_NODE_BINARY")):
        raise RuntimeError("Reviewed Node-action artifact runtime is not available")
    if sum(b["declaration_visibility"] == "private" for t in TARGETS for b in t["audit_bindings"]) != 0:
        raise RuntimeError("Wrong private audit count")
    if not 1 <= M["preservation"]["retention_days"] <= 90 or not 60 <= M["preservation"]["transport_seconds"] <= 600:
        raise RuntimeError("Invalid bounded artifact transport limits")
    if M["preservation"]["upload_overwrite"] is not False:
        raise RuntimeError("Artifact replacement is forbidden")
    if M["cohort_budget_seconds"] <= 4200:
        raise RuntimeError("Cohort budget cannot safely enter a three-stage target")
    write_json("input_identity.json", {
        "manifest": manifest_identity, "controller": ident(Path(__file__).read_bytes()),
        "source_catalog": ident(catalog_bytes), "provider_catalog": ident(provider_bytes),
        "source_commit": HEAD, "targets": 3, "audits": 5, "local_predicate_refutation_modules": 0,
        "p196_impossibility_claims": 0,
        "accepted": 209, "owned_PASS": 0, "original_202_reentry": False,
    })
    recover_original_zero_entry()



def redact_transport(text):
    replacements = 0
    secrets = [v for k, v in os.environ.items()
               if v and ("TOKEN" in k or k.endswith("_SECRET")) and len(v) >= 8]
    for secret in sorted(set(secrets), key=len, reverse=True):
        occurrences = text.count(secret)
        if occurrences:
            text = text.replace(secret, "[REDACTED_CREDENTIAL]")
            replacements += occurrences
    text, query_count = re.subn(r"https?://[^\s'\"<>?]+\?[^\s'\"<>]*",
                               "[REDACTED_SIGNED_OR_QUERY_URL]", text)
    return text, replacements + query_count

def public_exception(exc):
    message, redactions = redact_transport(str(exc))
    return {"type": type(exc).__name__, "message": message, "redactions": redactions}

def transport_environment():
    env = clean_environment()
    for key in ("ACTIONS_RUNTIME_TOKEN", "ACTIONS_RESULTS_URL", "ACTIONS_RUNTIME_URL"):
        if os.environ.get(key):
            env[key] = os.environ[key]
    env.pop("GITHUB_TOKEN", None)
    return env

def parse_action_outputs(path):
    if not path.is_file():
        raise RuntimeError("Uploader output file absent")
    lines = path.read_text().splitlines()
    result, index = {}, 0
    while index < len(lines):
        line = lines[index]
        index += 1
        if not line:
            continue
        if "<<" in line and ("=" not in line or line.index("<<") < line.index("=")):
            key, delimiter = line.split("<<", 1)
            chunks = []
            while index < len(lines) and lines[index] != delimiter:
                chunks.append(lines[index])
                index += 1
            if index == len(lines):
                raise RuntimeError("Unterminated action output")
            index += 1
            value = "\n".join(chunks)
        elif "=" in line:
            key, value = line.split("=", 1)
        else:
            raise RuntimeError("Unexpected action output format")
        if key in result:
            raise RuntimeError("Duplicate action output")
        result[key] = value
    return result


def setup_uploader():
    global UPLOADER
    folder = ROOT / "official-upload-artifact"
    env = clean_environment()
    required_run("uploader-init", ["git", "init", folder], ROOT, env)
    required_run("uploader-fetch", ["git", "fetch", "--depth", "1", "https://github.com/actions/upload-artifact", UPLOADER_COMMIT], folder, env)
    required_run("uploader-checkout", ["git", "checkout", "--detach", "FETCH_HEAD"], folder, env)
    pin = required_run("uploader-pin", ["git", "rev-parse", "HEAD"], folder, env)
    if pin["stdout"].strip() != UPLOADER_COMMIT:
        raise RuntimeError("Official artifact uploader commit mismatch")
    UPLOADER = folder / "dist" / "upload" / "index.js"
    if not UPLOADER.is_file():
        raise RuntimeError("Pinned official uploader entry absent")
    node = Path(os.environ["FFBA_NODE_BINARY"])
    version = required_run("uploader-node-version", [node, "--version"], ROOT, env)
    if not version["stdout"].strip().startswith("v24."):
        raise RuntimeError("The reviewed uploader requires the Node24 action runtime")
    write_json("uploader_identity.json", {
        "commit": UPLOADER_COMMIT, "entry": file_identity(UPLOADER),
        "node": file_identity(node), "version": version["stdout"],
        "overwrite": False, "credential_scope": "OFFICIAL_UPLOADER_ONLY",
    })

def package_files(label, paths):
    if not re.fullmatch(r"[a-z0-9-]+", label):
        raise RuntimeError("Unsafe artifact label")
    destination = PACKAGES / (label + ".tar.gz")
    if destination.exists():
        raise RuntimeError("Artifact package cannot be overwritten")
    with tarfile.open(destination, "x:gz") as archive:
        seen = set()
        for name, path in paths:
            if name in seen or name.startswith("/") or ".." in name.split("/"):
                raise RuntimeError("Invalid or duplicate package member")
            if not path.is_file() or path.is_symlink():
                raise RuntimeError("Only literal regular files enter object packages")
            seen.add(name)
            info = archive.gettarinfo(str(path), arcname=name)
            info.uid = info.gid = 0
            info.uname = info.gname = ""
            info.mtime = 0
            with path.open("rb") as stream:
                archive.addfile(info, stream)
    return destination, file_identity(destination)


def uploaded_artifact_metadata(artifact_id, label):
    deadline = time.monotonic() + 110
    observations = []
    delays = (2, 5)
    for attempt in range(3):
        network_allowed()
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise RuntimeError("Artifact metadata propagation deadline reached; upload is not repeated")
        try:
            result = api("/actions/artifacts/" + artifact_id, timeout=min(30, remaining))
            observations.append({"attempt": attempt + 1, "http_status": 200, "observed_at": time.time()})
            write_json("artifact_metadata_probes/" + label + ".json",
                       {"artifact_id": artifact_id, "observations": observations, "upload_retries": 0})
            return result
        except urllib.error.HTTPError as exc:
            observations.append({"attempt": attempt + 1, "http_status": exc.code, "observed_at": time.time()})
            write_json("artifact_metadata_probes/" + label + ".json",
                       {"artifact_id": artifact_id, "observations": observations, "upload_retries": 0})
            if exc.code != 404 or NETWORK_BLOCKED is not None or attempt == 2:
                raise
            if time.monotonic() + delays[attempt] >= deadline:
                raise
            time.sleep(delays[attempt])
    raise RuntimeError("No artifact metadata result")


def upload_package(label, paths):
    global NETWORK_BLOCKED
    network_allowed()
    package, package_id = package_files(label, paths)
    private = ROOT / "transport_private"
    private.mkdir(exist_ok=True)
    out_path, err_path = private / (label + ".out"), private / (label + ".err")
    output_path = private / (label + ".outputs")
    output_path.touch(mode=0o600, exist_ok=False)
    name = "ffba-d-phase32-recovery-" + RUN + "-" + label
    env = transport_environment()
    env.update({
        "INPUT_NAME": name, "INPUT_PATH": str(package),
        "INPUT_IF-NO-FILES-FOUND": "error", "INPUT_OVERWRITE": "false",
        "INPUT_COMPRESSION-LEVEL": "0", "INPUT_INCLUDE-HIDDEN-FILES": "false",
        "INPUT_RETENTION-DAYS": str(M["preservation"]["retention_days"]),
        "GITHUB_OUTPUT": str(output_path),
    })
    start = time.monotonic()
    timeout = False
    with out_path.open("xb") as out, err_path.open("xb") as err:
        network_allowed()
        process = subprocess.Popen([os.environ["FFBA_NODE_BINARY"], str(UPLOADER)],
            cwd=ROOT, env=env, stdout=out, stderr=err, start_new_session=True)
        try:
            code = process.wait(timeout=M["preservation"]["transport_seconds"])
        except subprocess.TimeoutExpired:
            timeout = True
            os.killpg(process.pid, signal.SIGKILL)
            code = process.wait(timeout=30)


    logs = {}
    network_log = ""
    for stream, path in (("stdout", out_path), ("stderr", err_path)):
        raw = path.read_bytes()
        cleaned, count = redact_transport(raw.decode(errors="replace"))
        network_log += cleaned + "\n"
        public_path = EVIDENCE / "transport" / (label + "." + stream + ".txt")
        public_path.parent.mkdir(parents=True, exist_ok=True)
        public_path.write_text(cleaned)
        logs[stream] = {"original_identity": ident(raw), "published_identity": file_identity(public_path),
                        "redactions": count, "published_path": str(public_path.relative_to(EVIDENCE))}
        path.unlink()
    transport = {"label": label, "artifact_name": name, "package": package_id,
                 "exit_code": code, "wall_timeout": timeout,
                 "elapsed_seconds": time.monotonic() - start, "logs": logs}
    write_json("transport/" + label + ".json", transport)
    if re.search(r"(?:HTTP|status|error|response)[^\n]*(?:401|403|429)\b|rate limit exceeded|secondary rate limit", network_log, re.I):
        NETWORK_BLOCKED = {"transport": "official_uploader", "label": label,
                           "status": "OBSERVED_AUTH_OR_RATE_BLOCK_NO_RETRY", "observed_at": time.time()}
        write_json("network_backoff.json", NETWORK_BLOCKED)
        raise RuntimeError("Uploader authorization/rate block; no further network publication")
    if code != 0 or timeout:
        raise RuntimeError("Evidence upload failed; source entries remain consumed")
    outputs = parse_action_outputs(output_path)
    output_path.unlink()
    if not re.fullmatch(r"[0-9]+", outputs.get("artifact-id", "")):
        raise RuntimeError("Uploader did not return an artifact id")
    digest = outputs.get("artifact-digest", "")
    if not re.fullmatch(r"[0-9a-f]{64}", digest):
        raise RuntimeError("Uploader did not return an exact outer-archive digest")
    write_json("artifact_upload_outputs/" + label + ".json", {
        "artifact_id": int(outputs["artifact-id"]), "artifact_name": name,
        "outer_archive_sha256": digest, "run": RUN, "head": HEAD,
        "official_upload_exit_code": code, "package": package_id,
        "metadata_status": "NOT_YET_OBSERVED", "upload_retries": 0})
    metadata = uploaded_artifact_metadata(outputs["artifact-id"], label)
    if metadata["expired"] or metadata["name"] != name or metadata.get("digest") != "sha256:" + digest:
        raise RuntimeError("Uploaded artifact metadata mismatch")
    run = metadata["workflow_run"]
    if str(run["id"]) != RUN or run["head_sha"] != HEAD:
        raise RuntimeError("Uploaded artifact belongs to a different run/head")
    result = {"artifact_id": metadata["id"], "artifact_name": name,
              "run": RUN, "head": HEAD, "outer_archive": {
                  "bytes": metadata["size_in_bytes"], "sha256": digest},
              "package": package_id, "package_member": package.name,
              "transport": transport, "immutable_overwrite": False}
    ARTIFACT_HISTORY.append(result)
    write_json("artifacts/" + label + ".json", result)
    return result


def network_allowed():
    if NETWORK_BLOCKED is not None:
        raise RuntimeError("Network publication blocked after an observed transport limit or authorization failure")

def git_environment(remote=False):
    env = clean_environment()
    env.update({"GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": "/dev/null",
                "GIT_TERMINAL_PROMPT": "0", "LC_ALL": "C",
                "GIT_AUTHOR_NAME": "github-actions[bot]",
                "GIT_AUTHOR_EMAIL": "41898282+github-actions[bot]@users.noreply.github.com",
                "GIT_COMMITTER_NAME": "github-actions[bot]",
                "GIT_COMMITTER_EMAIL": "41898282+github-actions[bot]@users.noreply.github.com"})
    if remote:
        env["GIT_ASKPASS"] = str(ROOT / "git_askpass.py")
        env["GITHUB_TOKEN"] = TOKEN
    return env

def local_git(args, data=None, index=None, binary=False):
    env = git_environment()
    env["GIT_NO_LAZY_FETCH"] = "1"
    if index is not None:
        env["GIT_INDEX_FILE"] = str(index)
    argv = ["git", "--git-dir", str(ROOT / "evidence.git")] + list(args)
    remaining = 120 if GIT_METADATA_DEADLINE is None else min(120, GIT_METADATA_DEADLINE - time.monotonic())
    if remaining <= 0:
        raise RuntimeError("Bounded metadata transaction timed out")
    result = subprocess.run(argv, input=data, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            cwd=ROOT, env=env, timeout=remaining)
    if result.returncode:
        message, _ = redact_transport(result.stderr.decode(errors="replace"))
        raise RuntimeError("Local Git plumbing failed: " + message)
    return result.stdout if binary else result.stdout.decode().strip()

def remote_git(label, args):
    global NETWORK_BLOCKED
    network_allowed()
    private = ROOT / "transport_private"
    private.mkdir(exist_ok=True)
    outp, errp = private / (label + ".out"), private / (label + ".err")
    argv = ["git", "--git-dir", str(ROOT / "evidence.git"), "-c", "credential.helper="] + list(args)
    started = time.monotonic()
    timeout = False
    with outp.open("xb") as out, errp.open("xb") as err:
        proc = subprocess.Popen(argv, cwd=ROOT, env=git_environment(True),
                                stdout=out, stderr=err, start_new_session=True)
        try:
            code = proc.wait(timeout=300)
        except subprocess.TimeoutExpired:
            timeout = True
            os.killpg(proc.pid, signal.SIGKILL)
            code = proc.wait(timeout=30)
    record = {"label": label, "argv": argv, "exit_code": code,
              "wall_timeout": timeout, "elapsed_seconds": time.monotonic() - started}
    for kind, path in (("stdout", outp), ("stderr", errp)):
        raw = path.read_bytes()
        clean, count = redact_transport(raw.decode(errors="replace"))
        record[kind] = clean
        record[kind + "_original_identity"] = ident(raw)
        record[kind + "_redactions"] = count
        path.unlink()
    write_json("git_transport/" + label + ".json", record)
    if re.search(r"(?:HTTP|error:|returned error:)[^\n]*(?:403|429)\b", record["stderr"], re.I):
        NETWORK_BLOCKED = {"transport": "native_git", "label": label,
                           "status": "OBSERVED_403_OR_429_NO_RETRY", "observed_at": time.time()}
    if code or timeout:
        raise RuntimeError("Native Git transport failed; no source entry is authorized")
    return record


def rest_tree(sha):
    if sha is None:
        return {}
    if not re.fullmatch(r"[0-9a-f]{40}", sha):
        raise RuntimeError("Invalid immutable tree identity")
    if sha not in REST_TREE_CACHE:
        value = api("/git/trees/" + sha)
        if value.get("sha") != sha or value.get("truncated") is not False:
            raise RuntimeError("Exact nonrecursive Git tree is incomplete")
        entries = {}
        for row in value["tree"]:
            name = row["path"]
            if not name or "/" in name or name in entries or name in (".", ".."):
                raise RuntimeError("Invalid or duplicate shallow Git tree entry")
            entries[name] = (row["mode"], row["type"], row["sha"])
        REST_TREE_CACHE[sha] = entries
    return REST_TREE_CACHE[sha]

def rest_commit(sha):
    if not re.fullmatch(r"[0-9a-f]{40}", sha):
        raise RuntimeError("Invalid immutable commit identity")
    if sha not in REST_COMMIT_CACHE:
        value = api("/git/commits/" + sha)
        if value.get("sha") != sha:
            raise RuntimeError("Exact Git commit readback mismatch")
        REST_COMMIT_CACHE[sha] = value
    return REST_COMMIT_CACHE[sha]

def verify_tree_overlay(before_sha, after_sha, changes):
    before, after = rest_tree(before_sha), rest_tree(after_sha)
    by_child = {}
    for path, expected in changes.items():
        first, separator, rest = path.partition("/")
        by_child.setdefault(first, []).append((rest if separator else "", expected))
    for name in set(before) | set(after):
        if name not in by_child and before.get(name) != after.get(name):
            raise RuntimeError("Git Data overlay changed an untouched sibling")
    for name, items in by_child.items():
        current = after.get(name)
        if any(not rest for rest, _ in items):
            if len(items) != 1 or items[0][0] or current != items[0][1]:
                raise RuntimeError("Git Data overlay leaf differs from exact requested bytes")
            continue
        previous = before.get(name)
        if current is None or current[:2] != ("040000", "tree"):
            raise RuntimeError("Changed ancestor is not an exact directory")
        if previous is not None and previous[:2] != ("040000", "tree"):
            raise RuntimeError("Metadata write would replace a non-directory ancestor")
        verify_tree_overlay(previous[2] if previous else None, current[2], dict(items))

def existing_original_tags():
    tags = set()
    for source in TARGET_SOURCES:
        values = api("/git/matching-refs/tags/evidence/ffba-original-entry-" + source)
        if not isinstance(values, list):
            raise RuntimeError("Exact original-entry ref lookup did not return an array")
        for value in values:
            tags.add(value["ref"])
    return tags

def prepare_git_publication():
    global PUBLICATION_READY
    base = rest_commit(HEAD)
    rest_tree(base["tree"]["sha"])
    PUBLICATION_READY = True
    write_json("publication_transport.json", {
        "kind": "BOUNDED_NORMAL_GIT_DATA_API", "base_commit": HEAD,
        "base_tree": base["tree"]["sha"], "maximum_rest_requests": 750,
        "maximum_content_writes": 60, "transaction_seconds": 120,
        "native_git_pushes": 0, "write_retries": 0,
        "main_ref_updates": 0, "ref_deletions": 0,
        "credential": "ORIGINAL_ACTIONS_GITHUB_TOKEN_ONLY"})

def metadata_commit(parent, changes, message):
    global GIT_METADATA_DEADLINE
    previous_deadline = GIT_METADATA_DEADLINE
    GIT_METADATA_DEADLINE = time.monotonic() + 120
    try:
        if parent not in (HEAD, LAST_CHECKPOINT_COMMIT):
            raise RuntimeError("Metadata parent is outside this exact original run")
        base = rest_commit(parent)
        expected, rows = {}, []
        if not changes or len(changes) > 180:
            raise RuntimeError("Compact metadata transaction has an invalid file count")
        for path, data in changes:
            if (not path.startswith(PREFIX + "/") or ".." in path.split("/")
                    or path in expected or len(path.split("/")) > 18):
                raise RuntimeError("Metadata path is duplicate or outside the owned prefix")
            content = data.decode("utf-8")
            if content.encode("utf-8") != data:
                raise RuntimeError("Metadata is not exact UTF-8 text")
            expected[path] = ("100644", "blob", ident(data)["git_blob"])
            rows.append({"path": path, "mode": "100644", "type": "blob", "content": content})
        tree = api("/git/trees", "POST", {"base_tree": base["tree"]["sha"], "tree": rows})["sha"]
        verify_tree_overlay(base["tree"]["sha"], tree, expected)
        stamp = datetime.datetime.now(datetime.timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")
        person = {"name": "github-actions[bot]",
                  "email": "41898282+github-actions[bot]@users.noreply.github.com", "date": stamp}
        payload = {"message": message, "tree": tree, "parents": [parent],
                   "author": person, "committer": person}
        created = api("/git/commits", "POST", payload)
        commit = created["sha"]
        actual = rest_commit(commit)
        if actual["tree"]["sha"] != tree or [p["sha"] for p in actual["parents"]] != [parent]:
            raise RuntimeError("Created metadata commit has a different tree or parent")
        if actual["message"] != payload["message"]:
            raise RuntimeError("Created metadata commit message differs")
        for role in ("author", "committer"):
            if any(actual[role].get(k) != person[k] for k in ("name", "email", "date")):
                raise RuntimeError("Created metadata commit attribution differs")
        REST_CREATED_COMMITS[commit] = {"tree": tree, "leaves": expected}
        return commit, tree
    finally:
        GIT_METADATA_DEADLINE = previous_deadline

def push_new_tag(tag, commit, label):
    global GIT_METADATA_DEADLINE
    checkpoint_pattern = r"evidence/ffba-d-phase32-partition-recovery01-" + re.escape(RUN) + r"-[0-9]{4}"
    source_pattern = r"evidence/ffba-original-entry-(" + "|".join(TARGET_SOURCES) + r")"
    if not (re.fullmatch(checkpoint_pattern, tag) or re.fullmatch(source_pattern, tag)):
        raise RuntimeError("Tag is outside this exact checkpoint or source-entry scope")
    if commit not in REST_CREATED_COMMITS:
        raise RuntimeError("Only verified metadata commits created by this run may be tagged")
    ref = "refs/tags/" + tag
    previous_deadline = GIT_METADATA_DEADLINE
    GIT_METADATA_DEADLINE = time.monotonic() + 120
    try:
        # POST is atomic create-only. No PATCH, force update, up-to-date acceptance or retry exists.
        created = api("/git/refs", "POST", {"ref": ref, "sha": commit})
        if created.get("ref") != ref or created.get("object", {}).get("type") != "commit" or created["object"]["sha"] != commit:
            raise RuntimeError("New tag creation returned a different ref or commit")
        readback = api("/git/ref/tags/" + tag)
        if readback.get("ref") != ref or readback.get("object", {}).get("type") != "commit" or readback["object"]["sha"] != commit:
            raise RuntimeError("Create-only tag exact readback mismatch")
        result = {"tag": tag, "commit": commit, "method": "POST_CREATE_ONLY_201_THEN_EXACT_GET",
                  "create_response": created, "readback": readback, "write_retries": 0}
        write_json("rest_tags/" + label + ".json", result)
        return result
    finally:
        GIT_METADATA_DEADLINE = previous_deadline

def compact_receipt(record):
    value = json.loads(json.dumps(record))
    for stage in value.get("stages", {}).values():
        stage.pop("stdout", None)
        stage.pop("stderr", None)
    value.pop("exact_source_utf8", None)
    return value

def current_summary():
    SUMMARY["targets"] = [
        {"module": t["module"], "source": t.get("source", t["source_identity"]),
         "status": OUTCOMES[t["module"]]["status"],
         "verification_status": OUTCOMES[t["module"]].get("verification_status"),
         "verification_scope": t["verification_scope"], "proof_claim": t["proof_claim"],
         "expected_public_theorem_audits": t["expected_audit_count"],
         "invocations": OUTCOMES[t["module"]].get("invocations", 0),
         "record_path": OUTCOMES[t["module"]].get("record_path"),
         "blocked_by": OUTCOMES[t["module"]].get("blocked_by", []),
         "original_entry": OUTCOMES[t["module"]].get("original_entry")}
        for t in TARGETS if t["module"] in OUTCOMES]
    SUMMARY["verified_public_theorem_audits"] = sum(
        t["expected_audit_count"] for t in TARGETS
        if OUTCOMES.get(t["module"], {}).get("verification_status") == PASS)
    SUMMARY["verified_local_predicate_refutation_modules"] = sum(
        t["verification_scope"] == "LOCAL_PREDICATE_REFUTATION"
        and OUTCOMES.get(t["module"], {}).get("verification_status") == PASS
        for t in TARGETS)
    SUMMARY["usable_provider_count"] = len(PROVIDER_PINS)
    SUMMARY["artifact_count"] = len(ARTIFACT_HISTORY)
    SUMMARY["last_checkpoint_commit"] = LAST_CHECKPOINT_COMMIT
    return SUMMARY



def immutable_checkpoint(label, records=(), extra_paths=()):
    global CHECKPOINT_SEQUENCE, LAST_CHECKPOINT_COMMIT, LAST_CHECKPOINT_TREE, PUBLICATION_DONE
    CHECKPOINT_SEQUENCE += 1
    changes = []
    def add(relative, data):
        changes.append((PREFIX + "/results/" + relative, data))
        return ident(data)
    for record in records:
        data = (json.dumps(compact_receipt(record), ensure_ascii=False, indent=2) + "\n").encode()
        add(record["record_path"], data)
        for stage in record.get("stages", {}).values():
            for stream in ("stdout", "stderr"):
                path = EVIDENCE / (stage["label"] + "." + stream + ".txt")
                if path.is_file():
                    add("logs/" + path.name, path.read_bytes())
    for path in extra_paths:
        add(path.relative_to(EVIDENCE).as_posix(), path.read_bytes())
    snapshot = {"schema": "FFBA_WHOLE_C_IMMUTABLE_CHECKPOINT_V1",
                "sequence": CHECKPOINT_SEQUENCE, "label": label,
                "manifest": ident(MANIFEST_PATH.read_bytes()),
                "summary": current_summary(), "artifacts": ARTIFACT_HISTORY,
                "rest_requests": API_REQUESTS, "network_backoff": NETWORK_BLOCKED}
    data = (json.dumps(snapshot, ensure_ascii=False, indent=2) + "\n").encode()
    state_identity = add("STATE.json", data)
    parent = LAST_CHECKPOINT_COMMIT or HEAD
    commit, tree = metadata_commit(parent, changes,
        "Preserve whole-C checkpoint " + RUN + "/" + str(CHECKPOINT_SEQUENCE) + " " + label)
    tag = "evidence/ffba-d-phase32-partition-recovery01-" + RUN + "-" + str(CHECKPOINT_SEQUENCE).zfill(4)
    transport = push_new_tag(tag, commit, "checkpoint-" + str(CHECKPOINT_SEQUENCE).zfill(4))


    actual = REST_CREATED_COMMITS[commit]["leaves"].get(PREFIX + "/results/STATE.json")
    if actual != ("100644", "blob", state_identity["git_blob"]):
        raise RuntimeError("Published checkpoint STATE object mismatch")
    LAST_CHECKPOINT_COMMIT, LAST_CHECKPOINT_TREE = commit, tree
    PUBLICATION_DONE = True
    result = {"sequence": CHECKPOINT_SEQUENCE, "label": label, "commit": commit,
              "tree": tree, "tag": tag, "state": state_identity,
              "metadata_files_changed": len(changes), "objects_in_git": 0,
              "transport": transport}
    write_json("checkpoints/" + str(CHECKPOINT_SEQUENCE).zfill(4) + ".json", result)
    print(json.dumps({k: result[k] for k in ("sequence", "label", "commit", "tree", "tag")}), flush=True)
    return result

def reserve_original(target):
    if ORIGINAL_ZERO_ENTRY_VERIFIED is None:
        raise RuntimeError("Original zero-entry evidence is not preserved and verified")
    require_entry_budget()
    source_id = target["source"]["git_blob"]
    if target["max_original_compiler_entries"] != 1:
        raise RuntimeError("Invalid original-entry limit")
    entry = {"schema": "FFBA_ROOT361_ORIGINAL_ENTRY_V1", "module": target["module"],
             "source": target["source"], "run_id": RUN, "attempt": 1, "head": HEAD,
             "manifest": ident(MANIFEST_PATH.read_bytes()), "status": "RESERVED_RESULT_UNCOLLECTED",
             "original_zero_entry_recovery": ORIGINAL_ZERO_ENTRY_VERIFIED,
             "command_kind": "ONE_ORIGINAL_SOURCE_COMPILE_THEN_SAME_OBJECT_CHECK_AND_IMPORTED_AUDIT",
             "direct_project_providers": {
                 name: PROVIDER_PINS[name] for name in target["imports"] if name.startswith("P196.")}}
    data = (json.dumps(entry, sort_keys=True, indent=2) + "\n").encode()
    commit, tree = metadata_commit(HEAD,
        [(PREFIX + "/original_entries/" + source_id + ".json", data)],
        "Reserve one original FFBA source entry " + source_id)
    tag = "evidence/ffba-original-entry-" + source_id
    require_entry_budget()
    entry["claim_transport"] = push_new_tag(tag, commit, "claim-" + source_id)
    entry["claim_commit"], entry["claim_tag"] = commit, tag
    write_json("source_entries/" + source_id + ".json", entry)
    return entry

def preserve_compile_stage(index, record, source_path, object_path):
    paths = [("source/" + record["module"].replace(".", "/") + ".lean", source_path)]
    label = "target" + str(index).zfill(3)
    source_receipt = EVIDENCE / (label + "-compile.json")
    write_json(source_receipt.relative_to(EVIDENCE).as_posix(), record)
    paths.append(("compile_receipt.json", source_receipt))
    for stream in ("stdout", "stderr"):
        paths.append(("compile." + stream + ".txt", EVIDENCE / (label + "-compile." + stream + ".txt")))
    if object_path.is_file():
        paths.append(("object/" + record["module"].replace(".", "/") + ".olean", object_path))
    return upload_package(label + "-compile", paths)

def preserve_final_stage(index, record):
    label = "target" + str(index).zfill(3)
    receipt_path = EVIDENCE / (label + "-final.json")
    write_json(receipt_path.relative_to(EVIDENCE).as_posix(), record)
    paths = [("complete_receipt.json", receipt_path)]
    for stage in record.get("stages", {}).values():
        for stream in ("stdout", "stderr"):
            paths.append(("logs/" + stage["label"] + "." + stream + ".txt",
                          EVIDENCE / (stage["label"] + "." + stream + ".txt")))
    if record.get("imported_audit_path"):
        paths.append(("imported_audit.lean", Path(record["imported_audit_path"])))
    for item in record.get("object_versions", []):
        if item["stage"] != "compile":
            paths.append(("additional_emitted_objects/" + item["stage"] + ".olean", Path(item["path"])))
    return upload_package(label + "-result", paths)


def audit_bridge_probe(lean, env):
    specification = M["audit_probe"]
    if (specification["source"]["git_blob"] != "5d8d9acf66a37874984e19fcd87ad61cd3abf377"
            or specification["audit"]["git_blob"] != "1bbf054bfff84c3c873335d831bec8f22d691ea0"):
        raise RuntimeError("Changed reviewed private-audit probe")
    folder = ROOT / "audit_probe"
    folder.mkdir()
    source = blob(specification["source"]["git_blob"])
    audit = blob(specification["audit"]["git_blob"])
    checked(source, specification["source"], "Probe source")
    checked(audit, specification["audit"], "Probe imported audit")
    sp, op = folder / "FFBAPrivateAuditProbe.lean", folder / "FFBAPrivateAuditProbe.olean"
    ap = folder / "ProbeImportedAudit.lean"
    sp.write_bytes(source)
    ap.write_bytes(audit)
    penv = dict(env)
    penv["LEAN_PATH"] = str(folder) + os.pathsep + str(lean.parent.parent / "lib" / "lean")
    expected = ["_private.FFBAPrivateAuditProbe.0.FFBAPrivateAuditProbeNS.outerValue",
                "_private.FFBAPrivateAuditProbe.0.FFBAPrivateAuditProbeNS.Inner.nestedValue"]
    cr = run_process("probe-compile", [lean, "-j1", "-o", op, sp.name], folder, penv)
    inline = audit_output(cr, expected)
    record = {"schema": "FFBA_NONPROJECT_PRIVATE_AUDIT_BRIDGE_V1",
              "source": ident(source), "audit_source": ident(audit),
              "compile": cr, "inline_audit": inline,
              "project_source_entries": 0, "status": "PROBE_REJECTED"}
    original = file_identity(op) if op.is_file() else None
    record["object"] = original
    if inline["passed"] and original is not None and all(r["axioms"] == [] for r in inline["reports"]):
        ar = run_process("probe-imported-audit", [lean, "-j1", ap.name], folder, penv)
        imported = audit_output(ar, expected)
        record["imported"] = ar
        record["imported_audit"] = imported
        if imported["passed"] and all(r["axioms"] == [] for r in imported["reports"]):
            check_file(op, original, "SAME probe object after imported audit")
            record["status"] = "PROBE_PASS_NO_P196_CREDIT"


    write_json("audit_probe.json", record)
    paths = [("FFBAPrivateAuditProbe.lean", sp), ("ProbeImportedAudit.lean", ap),
             ("audit_probe.json", EVIDENCE / "audit_probe.json")]
    for stage in (cr, record.get("imported")):
        if stage is not None:
            for stream in ("stdout", "stderr"):
                paths.append((stage["label"] + "." + stream + ".txt",
                              EVIDENCE / (stage["label"] + "." + stream + ".txt")))
    if op.is_file():
        paths.append(("FFBAPrivateAuditProbe.olean", op))
    record["carrier"] = upload_package("audit-probe", paths)
    SUMMARY["audit_probe"] = {"status": record["status"], "carrier": record["carrier"],
                              "project_source_entries": 0}
    write_json("audit_probe.json", record)
    immutable_checkpoint("audit-probe", extra_paths=[EVIDENCE / "audit_probe.json"])
    if record["status"] != "PROBE_PASS_NO_P196_CREDIT":
        raise RuntimeError("Private audit bridge failed; every P196 source remains unentered")
    return record

def preserve_initial_context():
    reference = {"kind": "EXISTING_VERIFIED_ACCEPTED_CACHE_REFERENCE_ONLY",
                 "donors": PROVIDERS["donors"],
                 "owned_original_pass_receipts": [p["receipt"] for p in PROVIDERS["compiled_proof_providers"]],
                 "installed_provider_count": len(INITIAL_PROVIDER_MODULES),
                 "provider_context_index": file_identity(EVIDENCE / "provider_context_index.json"),
                 "new_provider_archive_uploaded": False}
    SUMMARY["initial_context_carrier"] = reference
    immutable_checkpoint("initial-context", extra_paths=[
        EVIDENCE / "provider_context_index.json", EVIDENCE / "runtime_identity.json",
        EVIDENCE / "uploader_identity.json", EVIDENCE / "input_identity.json",
        EVIDENCE / "activation.json"])
    return reference


def capture_emitted_object(record, path, stage):
    if not path.is_file():
        return None
    identity = file_identity(path)
    versions = record.setdefault("object_versions", [])
    for old in versions:
        if old["identity"] == identity:
            return old
    folder = ROOT / "quarantine" / record["source"]["git_blob"]
    folder.mkdir(parents=True, exist_ok=True)
    destination = folder / (stage + ".olean")
    shutil.copyfile(path, destination)
    check_file(destination, identity, "Captured emitted object")
    value = {"stage": stage, "identity": identity, "path": str(destination)}
    versions.append(value)
    return value

def check_target(index, target, lean, checker, env):
    global CURRENT_RECORD, CURRENT_INDEX
    name = "target" + str(index).zfill(3)
    sp, op = module_path(target["module"], ".lean"), module_path(target["module"], ".olean")
    if sp.exists() or op.exists():
        raise RuntimeError("Target destination already exists")
    assert_provider_integrity()
    live_claim()
    record = {"schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1", "module": target["module"],
              "source": target["source"], "exact_source_utf8": target["source_utf8"],
              "verification_scope": target["verification_scope"], "proof_claim": target["proof_claim"],
              "expected_public_theorem_audits": len(target["audits"]),
              "source_catalog": M["source_catalog"], "source_catalog_index": index - 1,
              "input_manifest": ident(MANIFEST_PATH.read_bytes()), "source_commit": HEAD,
              "original_catalog_sequence": target["original_catalog_sequence"],
              "runtime_integrity_before": assert_runtime_integrity(),
              "record_path": "targets/" + name + ".json", "imports": target["imports"],
              "status": "UNENTERED", "stages": {}, "invocations": 0,
              "accepted_provider_compiles": 0, "accepted_provider_replays": 0}
    CURRENT_RECORD, CURRENT_INDEX = record, index
    OUTCOMES[target["module"]] = record


    sp.parent.mkdir(parents=True, exist_ok=True)
    sp.write_bytes(SOURCE_BYTES[target["module"]])
    record["source_entry_claim_created"] = "UNKNOWN_UNTIL_EXACT_REF_READBACK"
    record["intended_claim_tag"] = "evidence/ffba-original-entry-" + target["source"]["git_blob"]
    record["original_entry"] = reserve_original(target)
    record["source_entry_claim_created"] = True
    record["status"] = "ORIGINAL_ENTRY_CLAIMED_RESULT_UNCOLLECTED"
    write_json(name + ".json", record)
    result = run_process(name + "-compile", [lean, "-j1", "-o", op, sp.relative_to(CONTEXT)], CONTEXT, env)
    record["invocations"] = 1
    record["stages"]["compile"] = result
    record["inline_axiom_audit"] = audit_output(result, target["audits"])
    record["source_after"] = file_identity(sp)
    emitted = capture_emitted_object(record, op, "compile")
    if emitted is not None:
        record["object"] = emitted["identity"]
    clean_source = record["source_after"] == target["source"]
    compile_ok = (result["exit_code"] == 0 and not result["wall_timeout"] and clean_source
                  and emitted is not None and record["inline_axiom_audit"]["passed"])
    record["status"] = "COMPILE_COLLECTED_AWAITING_CHECKS" if compile_ok else "COMPILE_OR_INLINE_AUDIT_REJECTED"
    if not compile_ok:
        op.unlink(missing_ok=True)
    capture_path = Path(emitted["path"]) if emitted else ROOT / "no-emitted-object"
    record["compile_carrier"] = preserve_compile_stage(index, record, sp, capture_path)
    record["compile_preserved_before_checker"] = True
    write_json(name + ".json", record)
    if compile_ok and STOP_SIGNAL is None:
        kr = run_process(name + "-official-checker", [checker, "-v", target["module"]], CONTEXT, env)
        record["stages"]["official_checker"] = kr
        after_checker = capture_emitted_object(record, op, "after-checker")
        object_same = after_checker is not None and after_checker["identity"] == record["object"]
        record["status"] = "OFFICIAL_CHECKER_REJECTED"
        checker_ok = (kr["exit_code"] == 0 and not kr["wall_timeout"] and object_same
                      and ("replaying " + target["module"]) in kr["stdout"])


        if checker_ok and STOP_SIGNAL is None:
            audit_text = build_imported_audit(target)
            audit_path = ROOT / ("Audit" + str(index) + ".lean")
            audit_path.write_text(audit_text)
            record["imported_audit_path"] = str(audit_path)
            record["imported_audit_source_utf8"] = audit_text
            ar = run_process(name + "-imported-audit", [lean, "-j1", audit_path], CONTEXT, env)
            record["stages"]["imported_axiom_audit"] = ar
            record["imported_axiom_audit"] = audit_output(ar, target["audits"])
            after_audit = capture_emitted_object(record, op, "after-imported-audit")
            same = after_audit is not None and after_audit["identity"] == record["object"]
            record["status"] = PASS if same and record["imported_axiom_audit"]["passed"] else "IMPORTED_AXIOM_AUDIT_REJECTED"
    if STOP_SIGNAL is not None and record["status"] != PASS:
        record["status"] = "INTERRUPTED_AFTER_ORIGINAL_ENTRY"
    if file_identity(sp) != target["source"]:
        record["status"] = "SOURCE_IDENTITY_CHANGED_REJECTED"
    assert_provider_integrity()
    record["provider_source_objects_unchanged"] = True
    record["runtime_integrity_after"] = assert_runtime_integrity()
    record["verification_status"] = record["status"]
    if record["status"] != PASS:
        op.unlink(missing_ok=True)
    record["final_carrier"] = preserve_final_stage(index, record)
    record["transport_status"] = "ARTIFACTS_VERIFIED_METADATA_PENDING"
    immutable_checkpoint(name, [record])
    record["transport_status"] = "ARTIFACTS_AND_IMMUTABLE_CHECKPOINT_VERIFIED"
    if record["status"] == PASS:
        PROVIDER_PINS[target["module"]] = {
            "source": target["source"], "object": record["object"], "imports": target["imports"],
            "origin": {"kind": "PRIOR_FULLY_CHECKED_PASS_THIS_COHORT",
                       "checkpoint_commit": LAST_CHECKPOINT_COMMIT,
                       "compile_carrier": record["compile_carrier"]["artifact_id"],
                       "final_carrier": record["final_carrier"]["artifact_id"]}}
    write_json(name + ".json", record)
    CURRENT_RECORD = None
    CURRENT_INDEX = None


def record_unentered(index, target, status, blockers=()):
    module = target["module"]
    source = target.get("source", target["source_identity"])
    roots = set()
    for name in blockers:
        prior = OUTCOMES.get(name, {})
        roots.update(prior.get("blocking_roots") or [name])
    record = {"module": module, "source": source, "status": status, "invocations": 0,
              "verification_scope": target["verification_scope"], "proof_claim": target["proof_claim"],
              "expected_public_theorem_audits": target["expected_audit_count"],
              "source_entry_claim_created": False, "blocked_by": list(blockers),
              "blocking_roots": sorted(roots),
              "record_path": "targets/target" + str(index).zfill(3) + ".json"}
    OUTCOMES[module] = record
    write_json(record["record_path"], record)
    return record

def finish_unentered(reason):
    records = []
    for index, target in enumerate(TARGETS, 1):
        if target["module"] in OUTCOMES:
            continue
        blockers = [i for i in target["imports"]
                    if i.startswith("P196.") and i not in PROVIDER_PINS]
        status = "UNENTERED_BLOCKED" if blockers else reason
        records.append(record_unentered(index, target, status, blockers))
    return records

def run_cohort(lean, checker, env):
    pending_records = []
    for index, target in enumerate(TARGETS, 1):
        if STOP_SIGNAL is not None:
            pending_records.extend(finish_unentered("UNENTERED_CANCELED"))
            break
        if time.time() >= ENTRY_CUTOFF or API_REQUESTS + 8 > 750:
            pending_records.extend(finish_unentered("UNENTERED_TIME_OR_TRANSPORT_BUDGET"))
            break
        blockers = [i for i in target["imports"]
                    if i.startswith("P196.") and i not in PROVIDER_PINS]
        if blockers:
            pending_records.append(record_unentered(index, target, "UNENTERED_BLOCKED", blockers))
            if len(pending_records) >= 8:
                immutable_checkpoint("blocked-segment", pending_records)
                pending_records = []
            continue
        if pending_records:
            immutable_checkpoint("blocked-segment", pending_records)
            pending_records = []
        check_target(index, target, lean, checker, env)
    if pending_records:
        immutable_checkpoint("unentered-final", pending_records)
    statuses = [OUTCOMES[t["module"]]["status"] for t in TARGETS]
    SUMMARY["status"] = "PASS" if all(s == PASS for s in statuses) else "COMPLETE_WITH_REJECTIONS_OR_UNENTERED"


def collect_incomplete_target(exc):
    if CURRENT_RECORD is None:
        return
    record = CURRENT_RECORD
    record["exception"] = public_exception(exc)
    if isinstance(exc, EntryBudgetReached) and "original_entry" not in record:
        record.update(status="UNENTERED_TIME_BUDGET", invocations=0, source_entry_claim_created=False)
        module_path(record["module"], ".lean").unlink(missing_ok=True)
        return
    record["last_stage_status_before_exception"] = record["status"]
    prior = record.get("verification_status")
    record["verification_status"] = prior if prior is not None else "INCOMPLETE_FINAL_INTEGRITY_NOT_ESTABLISHED"
    record["status"] = "PASS_TRANSPORT_PENDING" if prior == PASS else "INCOMPLETE_AFTER_ENTRY_OR_CLAIM"
    record["transport_status"] = "PENDING_NO_SOURCE_REENTRY"
    name = "target" + str(CURRENT_INDEX).zfill(3)
    intent = EVIDENCE / "intents" / (name + "-compile.json")
    if intent.is_file():
        observed = json.loads(intent.read_text())
        record["compiler_intent"] = observed
        if observed.get("status") == "PROCESS_CREATED_RESULT_UNCOLLECTED":
            record["invocations"] = 1
    if name + "-compile" in CREATED_PROCESSES:
        record["invocations"] = 1
        record["process_created_observation"] = CREATED_PROCESSES[name + "-compile"]
    elif record.get("source_entry_claim_created") and not record.get("invocations"):
        record["invocations"] = None
        record["source_entry_uncertain"] = True
    path = module_path(record["module"], ".olean")
    capture_emitted_object(record, path, "infrastructure-stop")
    path.unlink(missing_ok=True)
    write_json(name + ".json", record)


def final_evidence_artifact():
    write_json("summary.json", current_summary())
    paths = [(p.relative_to(EVIDENCE).as_posix(), p)
             for p in sorted(EVIDENCE.rglob("*")) if p.is_file()]
    if CURRENT_RECORD is not None:
        for item in CURRENT_RECORD.get("object_versions", []):
            paths.append(("current_emitted_objects/" + item["stage"] + ".olean", Path(item["path"])))
    carrier = upload_package("cohort-final", paths)
    SUMMARY["final_evidence_carrier"] = carrier
    return carrier

def retire_exact_branch():
    return {"retired": False, "reason": "PERMANENT_MAIN_NEVER_DELETED", "head": HEAD, "branch": BRANCH}


def recover_original_zero_entry():
    global ORIGINAL_ZERO_ENTRY_VERIFIED, NETWORK_BLOCKED
    authority = M["original_zero_entry_authority"]
    if authority["run"] != 52918038149 or authority["head"] != "522c9c3e18ad74a9fe5c0a0b7337f733b9f8f466":
        raise RuntimeError("Different original infrastructure-failure authority")
    if authority["fallback"]["artifact_id"] != 18310018390 or authority["fallback"]["outer_archive"] != {
            "bytes": 165190, "sha256": "f280ffc153cda1d42105bc113bb2d6e184c3d82513401e692962380a0f3bf945"}:
        raise RuntimeError("Different exact original fallback carrier")
    old_run = api("/actions/runs/" + str(authority["run"]))
    if (old_run["id"] != authority["run"] or old_run["run_attempt"] != 1
            or old_run["head_sha"] != authority["head"] or old_run["event"] != "push"
            or old_run["status"] != "completed" or old_run["conclusion"] != "failure"):
        raise RuntimeError("Original run is not the exact terminal attempt1 failure")
    archive_path = download_exact_donor(authority["fallback"])
    original_files, member_index = {}, []
    with zipfile.ZipFile(archive_path) as archive:
        infos = archive.infolist()
        if len(infos) > 140 or sum(item.file_size for item in infos) > 4 * 1024 * 1024:
            raise RuntimeError("Original fallback exceeds its fixed extraction bounds")
        seen = set()
        for item in infos:
            path = item.filename
            parts = path.rstrip("/").split("/")
            if (not path or path.startswith("/") or "\\" in path or any(p in ("", ".", "..") for p in parts)
                    or path in seen or parts[0] not in ("evidence", "quarantine", "artifact_packages")):
                raise RuntimeError("Original fallback contains an unsafe or duplicate member")
            seen.add(path)
            mode = (item.external_attr >> 16) & 0o170000
            if item.is_dir():
                if mode not in (0, 0o040000):
                    raise RuntimeError("Original fallback directory has a different type")
                continue
            if mode not in (0, 0o100000) or item.flag_bits & 1:
                raise RuntimeError("Original fallback member is not an unencrypted regular file")
            data = archive.read(item)
            if len(data) != item.file_size:
                raise RuntimeError("Original fallback member length mismatch")
            member_index.append({"path": path, **ident(data)})
            if path.startswith("evidence/"):
                data.decode("utf-8")
                original_files[path] = data
    recovery_root = EVIDENCE / "original-run52918038149"
    preserved_paths = []
    for path, data in original_files.items():
        destination = recovery_root / path.removeprefix("evidence/")
        destination.parent.mkdir(parents=True, exist_ok=True)
        with destination.open("xb") as output:
            output.write(data)
        preserved_paths.append(destination)
    write_json("original_evidence_members.json", {
        "original_run": authority["run"], "original_head": authority["head"],
        "artifact": authority["fallback"], "archive_identity": file_identity(archive_path),
        "members": member_index, "admission_status": "NOT_YET_VERIFIED"})
    for path, data in original_files.items():
        if path.startswith("evidence/git_transport/") and path.endswith(".json"):
            diagnostic = json.loads(data)
            if diagnostic.get("exit_code") or diagnostic.get("wall_timeout"):
                print(json.dumps({"recovered_original_git_record": path,
                                  "identity": ident(data), "record": diagnostic}), flush=True)
    def old_json(path):
        if path not in original_files:
            raise RuntimeError("Required original evidence member absent: " + path)
        return json.loads(original_files[path])
    old_summary = old_json("evidence/summary.json")
    old_input = old_json("evidence/input_identity.json")
    old_activation = old_json("evidence/activation.json")
    if (str(old_summary.get("run_id")) != str(authority["run"])
            or old_summary.get("head") != authority["head"]
            or old_summary.get("branch") != "main" or old_summary.get("status") != "INCOMPLETE"):
        raise RuntimeError("Original summary is not the exact incomplete run")
    if any(old_summary.get(k) != 0 for k in
           ("accepted_provider_compiles", "accepted_provider_replays", "verified_public_theorem_audits")):
        raise RuntimeError("Original summary does not preserve zero proof activity")
    if old_summary.get("exception", {}).get("message") != "Native Git transport failed; no source entry is authorized":
        raise RuntimeError("The original failure is not the recorded Native Git publication failure")
    for key in ("manifest", "controller", "source_catalog", "provider_catalog"):
        if old_input.get(key) != authority["input_identities"][key]:
            raise RuntimeError("Original input identity differs: " + key)
    if (old_input.get("source_commit") != authority["head"] or old_input.get("targets") != 3
            or old_input.get("audits") != 5 or old_input.get("accepted") != 209
            or old_input.get("owned_PASS") != 0):
        raise RuntimeError("Original context/source counts differ")
    if (old_activation.get("commit") != authority["head"]
            or old_activation.get("activation", {}).get("source_git_blobs") != list(TARGET_SOURCES)
            or old_activation.get("activation", {}).get("manifest") != authority["input_identities"]["manifest"]):
        raise RuntimeError("Original activation does not bind these exact three sources")
    summary_targets = old_summary.get("targets", [])
    if len(summary_targets) != len(TARGETS):
        raise RuntimeError("Original final target partition is incomplete")
    preserved_records = []
    for index, (target, row) in enumerate(zip(TARGETS, summary_targets), 1):
        expected_source = target["source"]
        record_path = "targets/target" + str(index).zfill(3) + ".json"
        record = old_json("evidence/" + record_path)
        for value in (row, record):
            if (value.get("module") != target["module"] or value.get("source") != expected_source
                    or value.get("status") not in ("UNENTERED_INFRASTRUCTURE_STOP", "UNENTERED_BLOCKED")
                    or type(value.get("invocations")) is not int or value["invocations"] != 0
                    or value.get("original_entry") is not None or value.get("record_path") != record_path):
                raise RuntimeError("Exact original target is not proven unentered")
            expected_blockers = ([name for name in target["imports"] if name.startswith("P196.")]
                                 if value["status"] == "UNENTERED_BLOCKED" else [])
            if value.get("blocked_by") != expected_blockers:
                raise RuntimeError("Original unentered target blockers differ from its exact direct imports")
        if row["status"] != record["status"] or record.get("blocking_roots") != sorted(set(expected_blockers)):
            raise RuntimeError("Original summary, target status and blocking roots disagree")
        if (record.get("source_entry_claim_created") is not False
                or record.get("stages") or record.get("object") or record.get("object_versions")):
            raise RuntimeError("Original target has a source claim, process stage or emitted object")
        preserved_records.append(record)
    for path in original_files:
        if path.startswith("evidence/source_entries/") or re.match(r"evidence/(?:intents|processes)/target[0-9]+-", path):
            raise RuntimeError("Original fallback contains source-entry or target-process evidence")
    if "evidence/network_backoff.json" in original_files:
        NETWORK_BLOCKED = {"transport": "original_run_recovery", "status": "ORIGINAL_AUTH_OR_RATE_BLOCK",
                           "original_record": old_json("evidence/network_backoff.json")}
        write_json("network_backoff.json", NETWORK_BLOCKED)
        raise RuntimeError("Original authorization/rate block forbids a transport substitute")
    git_record = old_json("evidence/git_transport/checkpoint-0001-push.json")
    argv = git_record.get("argv", [])
    old_tag = "refs/tags/evidence/ffba-d-phase32-partition-fresh01-52918038149-0001"
    if (git_record.get("label") != "checkpoint-0001-push" or len(argv) != 10
            or argv[:2] != ["git", "--git-dir"]
            or not argv[2].endswith("/ffba-d-phase32-partition-52918038149/evidence.git")
            or argv[3:9] != ["-c", "credential.helper=", "push", "--porcelain",
                              "--force-with-lease=" + old_tag + ":", "https://github.com/" + REPO + ".git"]
            or not re.fullmatch(r"[0-9a-f]{40}:" + re.escape(old_tag), argv[9])):
        raise RuntimeError("Original Git failure is not the exact initial-checkpoint create-only push")
    if (git_record.get("wall_timeout") is not True or git_record.get("exit_code") != -9
            or not 299 <= git_record.get("elapsed_seconds", 0) <= 335):
        raise RuntimeError("Original Git result is not the bounded transport timeout covered by this correction")
    for stream in ("stdout", "stderr"):
        if not isinstance(git_record.get(stream), str):
            raise RuntimeError("Original sanitized Git stream is incomplete")
    transport_text = git_record["stdout"] + "\n" + git_record["stderr"]
    if re.search(r"(?:HTTP|error:|status|response)[^\n]*(?:401|403|429)\b|rate limit exceeded|secondary rate limit|authentication failed|permission.*denied|access.*denied", transport_text, re.I):
        NETWORK_BLOCKED = {"transport": "original_run_recovery", "status": "ORIGINAL_AUTH_OR_RATE_BLOCK",
                           "label": git_record["label"]}
        write_json("network_backoff.json", NETWORK_BLOCKED)
        raise RuntimeError("An observed original access/rate refusal cannot be bypassed")
    existing = existing_original_tags()
    if any("refs/tags/evidence/ffba-original-entry-" + source in existing for source in TARGET_SOURCES):
        raise RuntimeError("An exact source became claimed after the original zero-entry run")
    recovered = {"schema": "FFBA_ORIGINAL_ZERO_ENTRY_RECOVERY_V1",
                 "original_run": authority["run"], "original_head": authority["head"],
                 "original_artifact": authority["fallback"], "archive_identity": file_identity(archive_path),
                 "original_input": old_input, "original_target_records": preserved_records,
                 "native_git_failure": git_record, "members": member_index,
                 "permanent_entry_refs_before_admission": sorted(existing),
                 "source_invocations": 0, "source_entry_claims": 0,
                 "scope": "RECOVER_ORIGINAL_EVIDENCE_THEN_PERMIT_FIRST_SOURCE_ENTRY_ONLY"}
    write_json("original_zero_entry_recovery.json", recovered)
    print(json.dumps({"recovered_original_native_git_failure": git_record}), flush=True)
    print(json.dumps({"original_zero_entry_records": preserved_records}), flush=True)
    checkpoint = immutable_checkpoint("original-zero-entry-recovery",
        extra_paths=preserved_paths + [EVIDENCE / "original_zero_entry_recovery.json"])
    ORIGINAL_ZERO_ENTRY_VERIFIED = {"record": file_identity(EVIDENCE / "original_zero_entry_recovery.json"),
                                    "checkpoint": checkpoint, "original_run": authority["run"]}
    SUMMARY["original_zero_entry_recovery"] = ORIGINAL_ZERO_ENTRY_VERIFIED

def main():
    signal.signal(signal.SIGTERM, request_stop)
    signal.signal(signal.SIGINT, request_stop)
    final_checkpoint = None
    try:
        preflight()
        lean, checker, env = setup_runtime()
        setup_uploader()
        audit_bridge_probe(lean, env)
        hydrate_providers()
        preserve_initial_context()
        SUMMARY["status"] = "RUNNING_DEPENDENCY_GATED_NEW_SOURCES"
        run_cohort(lean, checker, env)
    except Exception as exc:
        if ACTIVE_PROCESS is not None:
            request_stop(signal.SIGTERM, None)
            try:
                ACTIVE_PROCESS.wait(timeout=30)
            except subprocess.TimeoutExpired:
                pass
        SUMMARY["status"] = "INCOMPLETE"
        SUMMARY["exception"] = public_exception(exc)
        print(json.dumps({"controller_exception": SUMMARY["exception"]}), flush=True)
        try:
            collect_incomplete_target(exc)
        except Exception as collection_error:
            SUMMARY["collection_error"] = public_exception(collection_error)
        finish_unentered("UNENTERED_INFRASTRUCTURE_STOP")
    finally:
        write_json("summary.json", current_summary())
        if PUBLICATION_READY:
            try:
                if UPLOADER is not None:
                    final_evidence_artifact()
                elif any(r.get("invocations", 0) for r in OUTCOMES.values()):
                    raise RuntimeError("Entered source evidence has no initialized object transport")
                final_checkpoint = immutable_checkpoint(
                    "final", list(OUTCOMES.values()),
                    [p for p in sorted(EVIDENCE.rglob("*"))
                     if p.is_file() and p.relative_to(EVIDENCE).parts[0] in
                     ("summary.json", "input_identity.json", "deadline.json", "network_backoff.json",
                      "original-run52918038149", "original_evidence_members.json")])
            except Exception as preservation_error:
                SUMMARY["final_preservation_error"] = public_exception(preservation_error)
                print(json.dumps({"final_preservation_error": SUMMARY["final_preservation_error"]}), flush=True)
                write_json("final_preservation_error.json", SUMMARY["final_preservation_error"])
                print("Final preservation is incomplete; consumed source claims forbid recompilation.", flush=True)


        if final_checkpoint is not None:
            try:
                SUMMARY["retirement"] = retire_exact_branch()
                write_json("retirement.json", SUMMARY["retirement"])
                immutable_checkpoint("retirement", extra_paths=[EVIDENCE / "retirement.json"])
            except Exception as retirement_error:
                SUMMARY["retirement_error"] = public_exception(retirement_error)
                print(json.dumps({"retirement_error": SUMMARY["retirement_error"]}), flush=True)
                write_json("retirement_error.json", SUMMARY["retirement_error"])
        askpass = ROOT / "git_askpass.py"
        askpass.unlink(missing_ok=True)
    print(json.dumps({
        "status": SUMMARY["status"], "target_count": len(TARGETS),
        "fully_checked_passes": sum(r["status"] == PASS for r in OUTCOMES.values()),
        "verified_public_theorem_audits": SUMMARY.get("verified_public_theorem_audits", 0),
        "verified_local_predicate_refutation_modules": SUMMARY.get("verified_local_predicate_refutation_modules", 0),
        "p196_impossibility_claims": 0,
        "unentered": sum(r["status"].startswith("UNENTERED") for r in OUTCOMES.values()),
        "rest_requests": API_REQUESTS, "artifacts": len(ARTIFACT_HISTORY),
        "last_checkpoint_commit": LAST_CHECKPOINT_COMMIT,
        "retired": SUMMARY.get("retirement", {}).get("retired", False),
    }), flush=True)
    return 0 if SUMMARY["status"] == "PASS" and final_checkpoint is not None and "retirement_error" not in SUMMARY else 1

if __name__ == "__main__":
    sys.exit(main())
