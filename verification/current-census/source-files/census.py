#!/usr/bin/env python3
"""Finite final-candidate source census and ordinary Git DATA custody only."""
from __future__ import annotations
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
import runpy
import selectors
import signal
import stat
import subprocess
import sys
import time
import urllib.error
import urllib.request

sys.dont_write_bytecode = True
FIXED = json.loads(r'''{"schema":"p196.final-source-census.target.v1","repository":"taco-jpg/p196-algorithm","repository_id":"1417407400","root_agent":301,"github_actor_id":"128518157","controller_ref":"refs/heads/maintenance/final-source-census301-f21-f23-r1","custody_branch":"maintenance/final-source-census-data301-f21-f23-r1","expected_controller_parent":"4c57e2cf5095ef56772ddf34d953a9a94ad3d2f2","assembly_task":"p196-final-physical-migration-union-assembly-20261225","assembly_fence":21,"transport_task":"p196-final-immutable-base-transport-closure-20261225","transport_fence":23,"scope":"FINAL_CANDIDATE_SOURCE_CENSUS_DATA_ONLY","candidate":null,"measured_counts":null,"native_acceptance":false,"official_replay_credit":0,"accepted_source":{"bytes":2024545,"sha256":"e72d37460b48bc93cf1f699851556e2642dc19e75f1cd84f63998f0b9124d963","git_blob":"a5e334d2ec79dc9a829fcaa3cbbab2099a7aae36"},"accepted_producer_manifest":{"bytes":10057,"git_blob":"1bfd739670bcae93500c4cdf5ca97b9fdabc3a67","sha256":"50ea0ec25232731d92c2971854c7c7ef8f52fa0a6ce9fa6f0b533945cb392f93"},"accepted_controls":{"accepted/final_full_gate.py":{"bytes":31662,"git_blob":"020d150a86df956f07109b5b4a8f6bdff68dab8c","sha256":"52aafc34880c7de13328ab7652e4d4cf00819df13aebba36a8da9ed63945cc17"},"accepted/prepare_runtime.py":{"bytes":22094,"git_blob":"2e73a5e2d6cdee3783c27d627eae41cb9ade67d7","sha256":"9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087"},"accepted/compiler_policy_transition.py":{"bytes":22363,"git_blob":"aceefc2554bb081b7b605d61b989ae0067e05282","sha256":"e8d13cee3e91961b6c12f7e0aff5d9b6e4ca931941fa524fa954ae550f250cc5"},"accepted/test_compiler_policy_transition.py":{"bytes":61719,"git_blob":"465fc037405a1cd217bc761de56b3475a01d1dff","sha256":"c81d13547f577a18d61579f8f63c092cb736efe1d9da197d1e16dd63a3d0dbed"},"accepted/workflow.yml.in":{"bytes":34115,"git_blob":"a490b15af57734c4d437bcc840889068dfa7bfe3","sha256":"01886f91f9aa6e65ffa13aa4eb410df396d23991b8270f8be695ede309e4c462"},"accepted/report_validation.py":{"bytes":31541,"git_blob":"28139b66f41d5fc360aca27a712edffc7ffed720","sha256":"d6aab9cb12b1e9bc93b9b1744b7eac5ada3c5b4cf0c91b30d3d4dda26b83c780"},"accepted/run_phase.py":{"bytes":15646,"git_blob":"97178672b32b88ac5ccc8b5c1aa600fdd5b7b4a4","sha256":"f15a65ac32846a44d4f92473b71b5e45df252990376da00ab9462e08ffebe429"},"accepted/vendor/check_composed_evidence.py":{"bytes":178720,"git_blob":"a7a8153479ce84fbe05ee20d6d0dd693ddb132fb","sha256":"ff04626770086766d1b6a38e9ee80f216851fbaa3654e4f06564e3b71ba184f2"},"accepted/vendor/registry_fragments.py":{"bytes":3107,"git_blob":"cd0b524a26a276719bf060535b98af0982169029","sha256":"16f39660d35ed46cf2e6c6fa07bb6038696cf017b7e1e02ef88195987bee6790"},"accepted/literal_audit_validation.py":{"bytes":16577,"git_blob":"ba95e4a9a9077e9eb81afe00eb4f9e0d03cb3598","sha256":"2c2016c818bd1d463702b981decee373f2a90555977b98db133a6ec161e5fd61"},"accepted/compilation_progress.py":{"bytes":35594,"git_blob":"d3514c1be2768bba9d60db4156a0c7c3c2661705","sha256":"a3ff2020b1fce5b0c45ecaffae0de99be9d919960f424640988d5c9f3fc05506"},"accepted/cache_metadata_preflight.py":{"bytes":10317,"git_blob":"6753b0977c112923d4645d400de9a146594e7179","sha256":"20b2d5c7fd817e1ba9206bdb98b74a5a58d7df72e656e870ff0937388ba3da4a"}},"snapshot_adapter":{"bytes":1918,"git_blob":"52a3d4347e5123b1705f3ecce4ed41de4e132334","sha256":"f7b087666fb15427f0f6a3ed4f788f0c42438aafd3249442b48a08a4826efca4"},"retained_r3_files":{"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackBoundary.lean":{"bytes":11946,"git_blob":"139d6701dc53c4101444fd641a96917c2d38aa4b","mode":"100644","sha256":"296eb0bc699a74268615efed62b6e11f384d8645a07e0125d96b5cf4b0ec17fb"},"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackEightDeparture.lean":{"bytes":25079,"git_blob":"f30d036cd3659f69c5639fa7e060b22f9cf5d6cb","mode":"100644","sha256":"3913ae3f49ad2d5d31e038fd174a795fe5526dcec30f0d50434cc1bdbadd33ae"},"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackNineCorridor.lean":{"bytes":13658,"git_blob":"6ccf2f10ae4d9366cb8b452e9933fe0be50da13c","mode":"100644","sha256":"8daf1cdbbec2bc20a2b6c698a4a7f939d6bf2f5420ffdf7308850575a7f2f897"},"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackOddDeparture.lean":{"bytes":25198,"git_blob":"53ce6e9cca657c9c763eee2c1bb001c957bcbbc7","mode":"100644","sha256":"f519063905678992870dcd52be6f3f8e9856de48bc8baa44eeda4512d53734b3"},"lean/P196/Foundations/LychrelDigitSums.lean":{"bytes":218869,"git_blob":"39ff10d576be64ebc72cb5269323f0378b1ada53","mode":"100644","sha256":"3f4bc3865bb6137b7ad155fbd8f4ef45351ec594467428643b90a09eec901889"},"lean/lake-manifest.json":{"bytes":110,"git_blob":"19485dc48aa0645b1ff30ed261b6d5c4eafdd19e","mode":"100644","sha256":"93f51e0e533f935c6b2cace71b8de50ba507f5b8608b8373b84c226067ad3331"},"lean/lakefile.toml":{"bytes":105,"git_blob":"c042d94099d3a864983ba27e588b25363f244414","mode":"100644","sha256":"e9ea9a8bac505b92328460ea6d2c7dd9faf7266aeeef5768f5afb087c0db1647"},"lean/lean-toolchain":{"bytes":25,"git_blob":"7aca1d8a939cc24c413eddd793671cdce7070b74","mode":"100644","sha256":"55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea"},"lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackEightDeparture.json":{"bytes":2108,"git_blob":"f5e4583ae438aa12ccece4104287bcd7f8db6b7c","mode":"100644","sha256":"475a0ea6ffe671b735c6df3d4cc461cfda6b06b0b1ef85aa60075ef1be5a1ff9"},"lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackNineCorridor.json":{"bytes":1945,"git_blob":"ecf4052ae247e6796577c2307f5ea358897cc189","mode":"100644","sha256":"83a43a62cb1b9a5bf489a1d7de8c7ca59252eea79bba43d0aa39d90b5149ef91"},"lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackOddDeparture.json":{"bytes":2071,"git_blob":"54fb0c3ba34972c04837d90312e28a7b7fce7682","mode":"100644","sha256":"abad1313680fe6fdaa00d202d38b5c58fd0fe5aed83d2af0dd86b32e76eb1497"},"reproduction/digit-carry/carry-profiles/one-low-two-back-eight-departure/ImportedAudit.lean":{"bytes":9715,"git_blob":"26711ac97e3916eb9fcbb8923f7a0098a0afb8f2","mode":"100644","sha256":"5d9582a74d9a62330a2566d8568d7667a406f0d2c187d73d7324130906007188"},"reproduction/digit-carry/carry-profiles/one-low-two-back-nine-corridor/ImportedAudit.lean":{"bytes":6621,"git_blob":"c291494ae21c03a7618f907138bc32a8da5fafd6","mode":"100644","sha256":"847cbf7bcd5b6a7712831b420049971f88b3827a8229c06a48b2c78fa3deb72f"},"reproduction/digit-carry/carry-profiles/one-low-two-back-odd-departure/ImportedAudit.lean":{"bytes":7250,"git_blob":"a402986da61df46b060c02594c57b13cfcaf803f","mode":"100644","sha256":"617c0bbf6b2b772074f532a44a0a43a5d289f1fdf564f1e16ed54a09bee7636f"}},"retained_r3_dependencies":{"P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary":["P196.Foundations.LychrelDigitSums"],"P196.DigitCarry.CarryProfiles.OneLowTwoBackEightDeparture":["P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary"],"P196.DigitCarry.CarryProfiles.OneLowTwoBackNineCorridor":["P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary"],"P196.DigitCarry.CarryProfiles.OneLowTwoBackOddDeparture":["P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary"],"P196.Foundations.LychrelDigitSums":["Std"]},"canonical_verifier":{"bytes":32413,"git_blob":"6c525c2261e20f137f513872d695d0040adf7200","sha256":"c042ba8b675226a7cdd56c9ede7d6f6fabd2914597e2681e1854f0179054251c"},"bounds":{"binding_bytes":16777216,"snapshot_bytes":16777216,"part_bytes":4194304,"command_stream_bytes":1048576,"capsule_bytes":4194304,"custody_input_bytes":44040192,"evidence_bytes":134217728,"publish_http_calls":48,"maximum_logical_parts":15,"measurement_seconds":900,"command_seconds":420,"publication_seconds":360,"memory_bytes":2147483648,"job_minutes":30},"original_endpoint_requests":0,"cache_actions":0,"compiler_invocations":0,"checker_invocations":0,"canonical_writes":0,"command_domain":["accepted final_full_gate.py seal","exact snapshot_adapter.py"],"final_full_and_current_runtime_remain_unbound":true,"failure_prefix_contract":"A source output stopped at the 16 MiB file bound may be preserved through at most bound+1 observed bytes, explicitly incomplete and unadmitted. Successful binding and snapshot each remain at most16MiB; every Git part is at most4MiB."}''')
TARGET_PIN = {"bytes":9580,"sha256":"c5a11199eac7dc5c873253b822ba61e026d421575fbf9180eb55a41234c83ddc","git_blob":"e4437dc37492bbe21a70b0d5b10eea9648102618"}
SCHEMA = "p196.final-source-census"
SCOPE = FIXED["scope"]
API_BASE = "https://api.github.com/repos/" + FIXED["repository"]
CONTROL_NAME = ".final-source-census"
WORKFLOW_PATH = ".github/workflows/final-source-census.yml"
SMALL_LIMIT = 262_144
FILE_LIMIT = 16_777_216
PART_LIMIT = 4_194_304
STREAM_LIMIT = 1_048_576
JSON_LIMIT = 6_291_456
EVIDENCE_LIMIT = 134_217_728
MEMORY_LIMIT = 2_147_483_648
TEST_COUNT = 12
DEADLINE = None
INTERRUPTED = None
BINDING_KEYS = ("source", "input", "authority", "assembly_lease", "assembly_original",
                "transport_lease", "transport_original")
SOURCE_FILES = set(FIXED["accepted_controls"]) | {
    "census.py", "test_census.py", "snapshot_adapter.py", "census-target.json", "workflow.yml.in"}
CONTROL_FILENAMES = {name: name.replace("_", "-") + ".json" for name in BINDING_KEYS}
LARGE_ROLES = ("final-binding.json", "final-source-snapshot.json",
               "seal.stdout", "seal.stderr", "snapshot.stdout", "snapshot.stderr")
SMALL_ROLES = (
    "context.json", "push-event.json", "source-validation.json", "authorization.stdout",
    "authorization.stderr", "authorization-exit.json", "authorization-failure.json",
    "measure-control-failure.json", "accepted-entry-control-failure.json",
    "syntax.stdout", "syntax.stderr", "syntax-exit.json", "tests.json",
    "tests.stdout", "tests.stderr", "test-exit.json", "seal.json", "snapshot.json",
    "seal-exception.json", "snapshot-exception.json", "census.json",
    "census-phase.json", "census-phase.log", "job-outcomes.json",
    "source-manifest.json", "binding.json", *CONTROL_FILENAMES.values())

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


def parse_json(raw):
    def bad_constant(value):
        raise Stop("non-finite JSON constant")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=no_duplicates,
                      parse_constant=bad_constant)


def begin_limits(seconds, cpu=120):
    global DEADLINE
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY_LIMIT, MEMORY_LIMIT))
    resource.setrlimit(resource.RLIMIT_CPU, (cpu, cpu))
    resource.setrlimit(resource.RLIMIT_FSIZE, (FILE_LIMIT + 1, FILE_LIMIT + 1))
    for signum in (signal.SIGTERM, signal.SIGINT, signal.SIGALRM):
        signal.signal(signum, signal_stop)
    DEADLINE = time.monotonic() + seconds
    signal.setitimer(signal.ITIMER_REAL, seconds)


def stable_stat(value):
    return (value.st_dev, value.st_ino, value.st_mode, value.st_size,
            value.st_mtime_ns, value.st_ctime_ns)


def read_file(path, limit):
    path = no_symlink_path(path)
    first = path.lstat()
    require(stat.S_ISREG(first.st_mode) and 0 <= first.st_size <= limit,
            "required bounded regular file absent")
    descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(descriptor, "rb") as handle:
        opened = os.fstat(handle.fileno())
        require(stable_stat(first) == stable_stat(opened), "file changed before open")
        raw = handle.read(limit + 1)
        require(stable_stat(opened) == stable_stat(os.fstat(handle.fileno())),
                "file changed during complete read")
    require(stable_stat(first) == stable_stat(path.lstat()), "file path changed")
    require(len(raw) == first.st_size and len(raw) <= limit, "file size changed")
    return raw


def output_bytes(root):
    root = no_symlink_path(root)
    if not root.exists():
        return 0
    require(root.is_dir(), "evidence root is not a directory")
    total = 0
    for path in root.iterdir():
        info = path.lstat()
        require(stat.S_ISREG(info.st_mode) and not path.is_symlink(),
                "evidence is a flat set of regular files")
        total += info.st_size
    require(total <= EVIDENCE_LIMIT, "aggregate evidence exceeds bound")
    return total


def validate_pin(pin):
    require(type(pin) is dict and set(pin) == {"bytes", "sha256", "git_blob"}
            and type(pin["bytes"]) is int and 0 <= pin["bytes"] <= 128 * 1024 * 1024
            and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"] or "") is not None
            and re.fullmatch(r"[0-9a-f]{40}", pin["git_blob"] or "") is not None,
            "complete identity required")
    return pin


def paths():
    workspace = no_symlink_path(Path(os.environ["GITHUB_WORKSPACE"])).resolve(strict=True)
    control = workspace / ".census-control" / CONTROL_NAME
    candidate = workspace / "candidate"
    evidence = no_symlink_path(Path(os.environ["RUNNER_TEMP"])).resolve(strict=True) / "p196-final-source-census"
    require(not evidence.is_relative_to(candidate) and not control.is_relative_to(candidate),
            "all controls and outputs must remain outside the candidate")
    return control, candidate, evidence


def validate_context(env, event):
    require(env.get("GITHUB_ACTIONS") == "true" and env.get("GITHUB_EVENT_NAME") == "push",
            "exact-parent update Actions push required")
    require(env.get("GITHUB_REPOSITORY") == FIXED["repository"]
            and env.get("GITHUB_REPOSITORY_ID") == FIXED["repository_id"]
            and env.get("GITHUB_REF") == FIXED["controller_ref"], "fixed provider context")
    require(env.get("GITHUB_ACTOR_ID") == FIXED["github_actor_id"]
            and env.get("GITHUB_RUN_ATTEMPT") == "1", "fixed actor and attempt")
    require(re.fullmatch(r"[1-9][0-9]*", env.get("GITHUB_RUN_ID", "")) is not None
            and re.fullmatch(r"[0-9a-f]{40}", env.get("GITHUB_SHA", "")) is not None,
            "actual run and controller required")
    require(event.get("ref") == FIXED["controller_ref"]
            and event.get("after") == env["GITHUB_SHA"]
            and event.get("before") == FIXED["expected_controller_parent"] and event.get("created") is False
            and event.get("deleted") is False and event.get("forced") is False,
            "single nonforce update from exact fixed parent only")
    return {name: env[name] for name in (
        "GITHUB_REPOSITORY", "GITHUB_REPOSITORY_ID", "GITHUB_REF", "GITHUB_SHA",
        "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_ACTOR_ID")}


def fixed_subject(manifest_pin, source_pin, candidate):
    require(type(candidate) is dict and set(candidate) == {"commit", "tree"}
            and all(type(candidate[k]) is str and re.fullmatch(r"[0-9a-f]{40}", candidate[k])
                    for k in candidate), "actual final candidate remains unbound")
    return {"source_manifest": manifest_pin, "source_approval": source_pin,
            "target": TARGET_PIN, "candidate": candidate, "scope": SCOPE,
            "controller_ref": FIXED["controller_ref"],
            "expected_controller_parent": FIXED["expected_controller_parent"],
            "custody_branch": FIXED["custody_branch"]}


def validate_approvals(docs, pins, manifest_pin, timestamp, minimum_remaining=0):
    source, approved, authority = (docs[k] for k in ("source", "input", "authority"))
    require(source.get("schema") == SCHEMA + ".source-approval.v1"
            and source.get("status") == "APPROVED_SOURCE_ONLY"
            and source.get("issuer_agent") == 301
            and source.get("actual_complete_source_read") is True
            and source.get("subject") == {"source_manifest": manifest_pin, "scope": SCOPE},
            "genuine Root SOURCE approval")
    candidate = approved.get("candidate")
    subject = fixed_subject(manifest_pin, pins["source"], candidate)
    require(approved.get("schema") == SCHEMA + ".input-approval.v1"
            and approved.get("status") == "APPROVED_EXACT_FINAL_CANDIDATE_CENSUS"
            and approved.get("issuer_agent") == 301
            and approved.get("subject") == subject
            and approved.get("safe_to_publish_complete_source_inventory") is True
            and approved.get("measured_counts") is None
            and approved.get("native_acceptance") is False
            and str(approved.get("github_actor_id")) == FIXED["github_actor_id"],
            "genuine exact candidate INPUT approval")
    validate_pin(approved.get("candidate_adoption_evidence"))
    require(authority.get("schema") == SCHEMA + ".authority.v1"
            and authority.get("status") == "AUTHORIZED_SINGLE_CENSUS_AND_DATA_PUBLICATION"
            and authority.get("issuer_agent") == 301
            and authority.get("subject") == subject
            and authority.get("source_approval") == pins["source"]
            and authority.get("input_approval") == pins["input"]
            and all(type(authority.get(k)) is int for k in
                    ("max_runs", "max_attempt", "max_census_commands", "max_git_http_calls"))
            and authority.get("max_runs") == 1 and authority.get("max_attempt") == 1
            and authority.get("max_census_commands") == 2
            and authority.get("max_git_http_calls") == 48
            and authority.get("allow_git_data_publication") is True
            and authority.get("canonical_mutation") is False
            and authority.get("native_acceptance") is False
            and authority.get("original_endpoint_requests") == 0
            and authority.get("cache_actions") == 0
            and authority.get("finite_grant_is_separate_from_renewable_leases") is True,
            "finite census-only authority")
    issued, expires = instant(authority["issued_at"]), instant(authority["expires_at"])
    require(0 < expires - issued <= 7200 and issued <= timestamp < expires
            and expires - timestamp >= minimum_remaining, "authority time window")
    for kind, fence in (("assembly", 21), ("transport", 23)):
        lease = docs[kind + "_lease"]
        require(authority.get(kind + "_task") == FIXED[kind + "_task"]
                and authority.get(kind + "_fence") == fence
                and authority.get(kind + "_lease") == pins[kind + "_lease"]
                and authority.get(kind + "_original") == pins[kind + "_original"],
                "authority exact current lease joins")
        require(lease.get("schema") == "p196.root." + kind + "-lease-evidence.v1"
                and lease.get("agent_id") == 301 and lease.get("fence") == fence
                and lease.get("task") == FIXED[kind + "_task"]
                and lease.get("original_evidence") == pins[kind + "_original"],
                "genuine normalized lease and original identity")
        require(instant(lease["observed_at"]) <= issued < instant(lease["expires_at"]),
                "lease was valid at authority issue")
    return {"candidate": candidate, "authority": pins["authority"],
            "expires_at": authority["expires_at"], "subject": subject}


def git_read(root, *arguments):
    argv = ["git", "--no-replace-objects", "-c", "core.preloadIndex=false",
            "-c", "core.packedGitWindowSize=16m", "-c", "core.packedGitLimit=64m",
            "-C", str(root), *arguments]
    result = subprocess.run(argv, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, timeout=20, check=False)
    require(len(result.stdout) <= STREAM_LIMIT and len(result.stderr) <= STREAM_LIMIT,
            "bounded controller Git metadata")
    if result.returncode:
        raise subprocess.CalledProcessError(result.returncode, argv,
                                            output=result.stdout, stderr=result.stderr)
    return result.stdout


def validate_controller(control, source_files, binding_pins):
    root = control.parent.resolve(strict=True)
    require(git_read(root, "rev-parse", "--show-toplevel").decode().strip() == str(root),
            "isolated controller root")
    parents = git_read(root, "rev-list", "--parents", "-n", "1", "HEAD").decode().split()
    require(parents == [os.environ["GITHUB_SHA"], FIXED["expected_controller_parent"]],
            "exact controller and sole parent")
    tree = git_read(root, "rev-parse", "--verify", "HEAD^{tree}").decode("ascii").strip()
    require(re.fullmatch(r"[0-9a-f]{40}", tree) is not None, "controller tree identity")
    require(git_read(root, "status", "--porcelain=v1", "--untracked-files=all") == b"",
            "controller tracked and untracked cleanliness")
    expected = {CONTROL_NAME + "/" + name: pin["git_blob"]
                for name, pin in source_files.items()}
    expected[CONTROL_NAME + "/source-manifest.json"] = identity(read_file(control / "source-manifest.json", SMALL_LIMIT))["git_blob"]
    expected[CONTROL_NAME + "/binding.json"] = identity(read_file(control / "binding.json", SMALL_LIMIT))["git_blob"]
    expected.update({CONTROL_NAME + "/" + CONTROL_FILENAMES[k]: pin["git_blob"]
                     for k, pin in binding_pins.items()})
    workflow = read_file(root / WORKFLOW_PATH, 262_144)
    template = read_file(control / "workflow.yml.in", 262_144).decode("utf-8")
    for marker, value in (("@@MANIFEST_PIN@@", os.environ["P196_CENSUS_MANIFEST_PIN"]),
                          ("@@BINDING_PIN@@", os.environ["P196_CENSUS_BINDING_PIN"])):
        require(template.count(marker) == 1, "one exact workflow substitution")
        template = template.replace(marker, value)
    require(workflow == template.encode("utf-8"), "whole rendered workflow differs")
    expected[WORKFLOW_PATH] = identity(workflow)["git_blob"]
    actual = {}
    for row in git_read(root, "ls-tree", "-r", "-z", "--full-tree", "HEAD").split(b"\0"):
        if not row:
            continue
        meta, path = row.split(b"\t", 1)
        mode, kind, blob = meta.decode("ascii").split()
        name = path.decode("utf-8")
        require(name not in actual and mode == "100644" and kind == "blob",
                "isolated ordinary controller leaf")
        actual[name] = blob
    require(actual == expected and len(actual) == 27, "exact 27-leaf controller")
    return {"commit": parents[0], "tree": tree, "sole_parent": parents[1],
            "whole_leaf_git_blobs": actual, "rendered_workflow": identity(workflow)}


def controls(control, evidence, minimum_remaining=0):
    expected_manifest = parse_json(os.environ["P196_CENSUS_MANIFEST_PIN"].encode("ascii"))
    expected_binding = parse_json(os.environ["P196_CENSUS_BINDING_PIN"].encode("ascii"))
    for pin in (expected_manifest, expected_binding):
        validate_pin(pin)
    manifest_raw = read_file(control / "source-manifest.json", SMALL_LIMIT)
    binding_raw = read_file(control / "binding.json", SMALL_LIMIT)
    exact_identity(manifest_raw, expected_manifest)
    exact_identity(binding_raw, expected_binding)
    manifest, binding = parse_json(manifest_raw), parse_json(binding_raw)
    require(manifest.get("schema") == SCHEMA + ".source-manifest.v1"
            and manifest.get("scope") == SCOPE and set(manifest["files"]) == SOURCE_FILES,
            "exact source manifest domain")
    for name, pin in manifest["files"].items():
        raw = read_file(control / name, 1_048_576)
        exact_identity(raw, pin)
        require(not ((control / name).stat().st_mode & 0o111), "source Git mode 100644")
    require(manifest["files"]["census-target.json"] == TARGET_PIN, "actual target pin")
    require(parse_json(read_file(control / "census-target.json", SMALL_LIMIT)) == FIXED,
            "complete target body and embedded FIXED differ")
    require({k: manifest["files"][k] for k in FIXED["accepted_controls"]} == FIXED["accepted_controls"],
            "all twelve accepted source bodies remain exact")
    require(manifest["files"]["snapshot_adapter.py"] == FIXED["snapshot_adapter"],
            "exact accepted snapshot adapter")
    require(set(binding) == {"schema", "source_manifest", *BINDING_KEYS}
            and binding["schema"] == SCHEMA + ".binding.v1"
            and binding["source_manifest"] == expected_manifest, "exact binding schema")
    pins, docs = {}, {}
    for name in BINDING_KEYS:
        pin = validate_pin(binding[name])
        raw = read_file(control / CONTROL_FILENAMES[name], SMALL_LIMIT)
        exact_identity(raw, pin)
        pins[name], docs[name] = pin, parse_json(raw)
    event_raw = read_file(Path(os.environ["GITHUB_EVENT_PATH"]), 1_048_576)
    context = validate_context(os.environ, parse_json(event_raw))
    approval = validate_approvals(docs, pins, expected_manifest, time.time(), minimum_remaining)
    controller = validate_controller(control, manifest["files"], pins)
    return {"schema": SCHEMA + ".source-validation.v1",
            "status": "APPROVED_EXACT_SOURCE_CENSUS_CONTROLS", "manifest": expected_manifest,
            "binding": expected_binding, "target": TARGET_PIN, "source_files": manifest["files"],
            "approvals": pins, "candidate": approval["candidate"], "authority": approval,
            "context": context, "controller": controller, "validated_at": now_text(),
            "native_acceptance": False}


def copy_control_receipts(control, evidence):
    names = ("source-manifest.json", "binding.json", *CONTROL_FILENAMES.values())
    for name in names:
        raw = read_file(control / name, SMALL_LIMIT)
        path = evidence / name
        if path.exists():
            require(read_file(path, SMALL_LIMIT) == raw, "retained control changed")
        else:
            write_new(evidence, name, raw)
    event = read_file(Path(os.environ["GITHUB_EVENT_PATH"]), 1_048_576)
    if not (evidence / "push-event.json").exists():
        write_new(evidence, "push-event.json", event, 1_048_576)


def tests_passed(evidence):
    result = parse_json(read_file(evidence / "tests.json", SMALL_LIMIT))
    require(result.get("tests_run") == TEST_COUNT and result.get("failures") == 0
            and result.get("errors") == 0 and result.get("skipped") == 0
            and result.get("exit_code") == 0, "actual twelve-test gate")
    for name in ("authorization-exit.json", "syntax-exit.json", "test-exit.json"):
        require(parse_json(read_file(evidence / name, SMALL_LIMIT)).get("exit_code") == 0,
                "actual prerequisite gate " + name)


def clean_child_environment(evidence):
    home = evidence.parent / "p196-census-python-home"
    home.mkdir(mode=0o700, exist_ok=True)
    environment = {"PATH": os.environ["PATH"], "HOME": str(home), "TMPDIR": os.environ["RUNNER_TEMP"],
            "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "PYTHONDONTWRITEBYTECODE": "1",
            "PYTHONOPTIMIZE": "0", "PYTHONNOUSERSITE": "1", "GIT_OPTIONAL_LOCKS": "0",
            "GIT_NO_LAZY_FETCH": "1", "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_CONFIG_COUNT": "3",
            "GIT_CONFIG_KEY_0": "core.preloadIndex", "GIT_CONFIG_VALUE_0": "false",
            "GIT_CONFIG_KEY_1": "core.packedGitWindowSize", "GIT_CONFIG_VALUE_1": "16m",
            "GIT_CONFIG_KEY_2": "core.packedGitLimit", "GIT_CONFIG_VALUE_2": "64m"}
    for name in ("GITHUB_ACTIONS", "GITHUB_EVENT_NAME", "GITHUB_EVENT_PATH",
                 "GITHUB_REPOSITORY", "GITHUB_REPOSITORY_ID", "GITHUB_REF", "GITHUB_SHA",
                 "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_ACTOR_ID",
                 "GITHUB_WORKSPACE", "RUNNER_TEMP",
                 "P196_CENSUS_MANIFEST_PIN", "P196_CENSUS_BINDING_PIN"):
        environment[name] = os.environ[name]
    return environment


def capture_command(evidence, name, argv, cwd, environment, timeout):
    require(name in ("seal", "snapshot"), "two census commands only")
    start = time.monotonic()
    deadline = start + min(timeout, remaining(timeout))
    record = {"schema": SCHEMA + ".command.v1", "command": name, "argv": argv,
              "cwd": str(cwd), "environment": environment, "started": now_text(),
              "status": "FAILED_TO_START", "returncode": None, "runner_exit_code": 127,
              "stdout": None, "stderr": None, "complete_streams": False,
              "timed_out": False, "overflow": False, "error": None}
    process = None
    selector = selectors.DefaultSelector()
    handles, written, observed = {}, {"stdout": 0, "stderr": 0}, {"stdout": 0, "stderr": 0}
    exit_seen = None
    kill_started = None
    try:
        for role in ("stdout", "stderr"):
            fd = os.open(evidence / (name + "." + role),
                         os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
            handles[role] = os.fdopen(fd, "wb")
        process = subprocess.Popen(argv, cwd=str(cwd), env=environment,
                                   stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE, start_new_session=True)
        for role in ("stdout", "stderr"):
            stream = getattr(process, role)
            os.set_blocking(stream.fileno(), False)
            selector.register(stream, selectors.EVENT_READ, role)
        while selector.get_map() or process.poll() is None:
            moment = time.monotonic()
            if moment >= deadline and process.poll() is None:
                record["timed_out"] = True
            if record["timed_out"] or record["overflow"]:
                if kill_started is None:
                    kill_started = moment
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                if moment - kill_started > 5:
                    record["error"] = {"type": "IncompleteStream", "message": "bounded kill/drain expired"}
                    break
            if process.poll() is not None:
                exit_seen = exit_seen or moment
                if selector.get_map() and moment - exit_seen > 3:
                    record["error"] = {"type": "IncompleteStream", "message": "descendant retained output"}
                    break
            for key, _mask in selector.select(0.05):
                block = os.read(key.fd, 65_536)
                if not block:
                    selector.unregister(key.fileobj)
                    continue
                role = key.data
                observed[role] += len(block)
                accepted = block[:max(0, STREAM_LIMIT - written[role])]
                handles[role].write(accepted)
                handles[role].flush()
                written[role] += len(accepted)
                if len(accepted) != len(block):
                    record["overflow"] = True


        if process.poll() is None:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        returncode = process.wait(timeout=5)
        record["returncode"] = returncode
        complete = (not record["timed_out"] and not record["overflow"]
                    and record["error"] is None and not selector.get_map())
        record["complete_streams"] = complete
        record["status"] = ("PASSED" if complete and returncode == 0 else
                            "FAILED" if complete else "INCOMPLETE_COMMAND_STREAM")
        record["runner_exit_code"] = (0 if record["status"] == "PASSED" else
                                      124 if record["timed_out"] else
                                      returncode if complete and 0 < returncode < 256 else 74)
    except BaseException as exc:
        record["error"] = receipt_error(exc)
    finally:
        if process is not None:
            if process.poll() is None:
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                try:
                    process.wait(timeout=5)
                except BaseException:
                    record["complete_streams"] = False
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            else:
                record["terminated_remaining_descendants"] = True
                record["complete_streams"] = False
                record["status"] = "INCOMPLETE_COMMAND_STREAM"
                record["runner_exit_code"] = 74
            for role in ("stdout", "stderr"):
                stream = getattr(process, role, None)
                if stream is not None:
                    stream.close()
        selector.close()
        for role, handle in handles.items():
            handle.flush()
            os.fsync(handle.fileno())
            handle.close()
            raw = read_file(evidence / (name + "." + role), STREAM_LIMIT)
            record[role] = {"identity": identity(raw), "observed_bytes": observed[role],
                            "complete": record["complete_streams"],
                            "explicit_prefix": record["overflow"] or not record["complete_streams"]}
        record["finished"] = now_text()
        record["elapsed_seconds"] = round(time.monotonic() - start, 6)
        record["interruption_signal"] = INTERRUPTED
        if INTERRUPTED is not None:
            record["status"] = "INTERRUPTED"
            record["complete_streams"] = False
            record["runner_exit_code"] = 128 + INTERRUPTED
            for role in ("stdout", "stderr"):
                if record.get(role) is not None:
                    record[role]["complete"] = False
                    record[role]["explicit_prefix"] = True
        write_new(evidence, name + ".json", canonical(record))
    return record


def accepted_entry(control, candidate, evidence, kind, commit, tree):
    require(kind in ("seal", "snapshot"), "accepted entrypoint domain")
    require(re.fullmatch(r"[0-9a-f]{40}", commit or "") is not None
            and re.fullmatch(r"[0-9a-f]{40}", tree or "") is not None,
            "exact candidate arguments")
    sys.path.insert(0, str((control / "accepted").resolve(strict=True)))
    if kind == "seal":
        script = control / "accepted" / "final_full_gate.py"
        arguments = [str(script), "seal", "--root", str(candidate), "--commit", commit,
                     "--tree", tree, "--output", str(evidence / "final-binding.json")]
    else:
        script = control / "snapshot_adapter.py"
        arguments = [str(script), str(control / "accepted"), str(candidate),
                     str(evidence / "final-binding.json"),
                     str(evidence / "final-source-snapshot.json")]
    sys.argv = arguments
    try:
        runpy.run_path(str(script), run_name="__main__")
        return 0
    except BaseException as exc:
        detail = {"schema": SCHEMA + ".accepted-command-exception.v1",
                  "command": kind, "effective_argv": arguments, "error": receipt_error(exc),
                  "git_stdout": None, "git_stderr": None, "native_verification": "not-run"}
        if isinstance(exc, (subprocess.CalledProcessError, subprocess.TimeoutExpired)):
            detail["failed_argv"] = exc.cmd
            detail["failed_returncode"] = getattr(exc, "returncode", None)
            detail["underlying_git_timed_out"] = isinstance(exc, subprocess.TimeoutExpired)
            for role, value in (("git_stdout", exc.stdout), ("git_stderr", exc.stderr)):
                if value is None:
                    continue
                require(type(value) is bytes, "observed Git stream is not raw bytes")
                retained = value[:STREAM_LIMIT]
                detail[role] = {"identity": identity(retained), "observed_identity": identity(value),
                                "observed_bytes": len(value), "encoding": "base64",
                                "complete": len(value) <= STREAM_LIMIT and not detail["underlying_git_timed_out"],
                                "explicit_prefix": len(value) > STREAM_LIMIT or detail["underlying_git_timed_out"],
                                "complete_body": base64.b64encode(retained).decode("ascii")}
        write_new(evidence, kind + "-exception.json", canonical(detail), PART_LIMIT)
        print(json.dumps({"accepted_command": kind, "error": detail["error"]}, sort_keys=True),
              file=sys.stderr)
        return 1


def join_source_outputs(control, candidate, source, binding_raw, snapshot_raw):
    sys.path.insert(0, str((control / "accepted").resolve(strict=True)))
    import final_full_gate as G
    binding = parse_json(binding_raw)
    state = G.policy_guard.source_contract(binding)
    require(binding["candidate_commit"] == source["candidate"]["commit"]
            and binding["candidate_tree"] == source["candidate"]["tree"],
            "measured final candidate differs from actual INPUT")
    snapshot = parse_json(snapshot_raw)
    require(snapshot["input_git_blob_sha1"] == state["mathematical_inputs"]
            and snapshot["source_modules_sha256"] == state["source_modules_sha256"]
            and snapshot["toolchain"] == state["toolchain"], "complete snapshot/source joins")
    require(G.sha(json.dumps(snapshot["registry"], sort_keys=True).encode()) == state["registry_sha256"],
            "full registry fingerprint")
    require(set(snapshot["origins"]) == set(snapshot["registry"]["projects"]),
            "all registry origin rows")
    require(set(state["native_inputs"]) == set(state["mathematical_inputs"]) | set(G.NATIVE_SIDE_INPUTS),
            "complete native input domain")
    mathematical = {name for name in state["tracked_inventory"]
                    if name.startswith("lean/")
                    and ".lake" not in name.split("/")
                    and (name.endswith((".lean", ".json", ".toml"))
                         or name.rsplit("/", 1)[-1] == "lean-toolchain")}
    require(mathematical == set(state["mathematical_inputs"]), "complete mathematical input domain")
    measured = {
        "tracked_files": len(state["tracked_inventory"]),
        "native_inputs": len(state["native_inputs"]),
        "mathematical_inputs": len(snapshot["input_git_blob_sha1"]),
        "registry_fragments": sum(name.startswith("lean/registry.d/") and name.endswith(".json")
                                  for name in snapshot["input_git_blob_sha1"]),
        "active_modules": len(snapshot["source_modules_sha256"]),
        "registered_projects": len(snapshot["registry"]["projects"]),
        "registered_endpoints": sum(len(p["endpoints"]) for p in snapshot["registry"]["projects"].values())}
    require(measured == state["counts"], "all seven actual counts")
    verifier = state["tracked_inventory"].get("tools/verify.py", {})
    require({k: verifier.get(k) for k in ("bytes", "sha256", "blob")} ==
            {"bytes": FIXED["canonical_verifier"]["bytes"],
             "sha256": FIXED["canonical_verifier"]["sha256"],
             "blob": FIXED["canonical_verifier"]["git_blob"]}, "exact complete-stream verifier")
    actual_r3 = {}
    for name, pin in FIXED["retained_r3_files"].items():
        expected = {"mode": pin["mode"], "bytes": pin["bytes"],
                    "sha256": pin["sha256"], "blob": pin["git_blob"]}
        require(state["tracked_inventory"].get(name) == expected, "retained R3 tuple changed: " + name)
        actual_r3[name] = expected
    for module in FIXED["retained_r3_dependencies"]:
        name = "lean/" + module.replace(".", "/") + ".lean"
        require(state["source_modules_sha256"].get(module) ==
                FIXED["retained_r3_files"][name]["sha256"], "retained R3 module digest")
    return {"counts": measured, "tracked_fingerprint_sha256": state["tracked_fingerprint_sha256"],
            "native_fingerprint_sha256": state["native_fingerprint_sha256"],
            "mathematical_fingerprint_sha256": state["mathematical_fingerprint_sha256"],
            "registry_sha256": state["registry_sha256"],
            "retained_r3": {"file_tuples": actual_r3, "module_count": 5,
                            "source_identity_equal": True, "runtime_equality": None,
                            "historical_receipt_execution": "not-repeated", "new_replay_credit": 0}}


def measure(control, candidate, evidence, source):
    result = {"schema": SCHEMA + ".census.v1", "status": "FAILED",
              "source": source, "commands": {}, "binding": None, "snapshot": None,
              "joined_source": None, "error": None, "started": now_text(),
              "native_acceptance": False, "official_replay_credit": 0,
              "runtime_preparation": "not-run", "cache_actions": 0}
    try:
        tests_passed(evidence)
        require(candidate.is_dir() and not candidate.is_symlink(), "isolated candidate checkout")
        for name in ("final-binding.json", "final-source-snapshot.json"):
            require(not (evidence / name).exists(), "new output only")
        executable = Path(sys.executable).resolve(strict=True)
        result["observed_python"] = {"path": str(executable), "version": sys.version,
                                     "identity": identity(read_file(executable, 64 * 1024 * 1024))}
        environment = clean_child_environment(evidence)
        for kind in ("seal", "snapshot"):
            argv = [str(executable), "-I", "-B", str(control / "census.py"), "accepted-entry",
                    "--kind", kind, "--commit", source["candidate"]["commit"],
                    "--tree", source["candidate"]["tree"]]
            record = capture_command(evidence, kind, argv, candidate, environment,
                                     FIXED["bounds"]["command_seconds"])
            result["commands"][kind] = record
            require(record["status"] == "PASSED" and record["complete_streams"]
                    and record["runner_exit_code"] == 0 and record["returncode"] == 0,
                    "accepted source command failed: " + kind)
        binding_raw = read_file(evidence / "final-binding.json", FILE_LIMIT)
        snapshot_raw = read_file(evidence / "final-source-snapshot.json", FILE_LIMIT)
        sys.path.insert(0, str((control / "accepted").resolve(strict=True)))
        import final_full_gate as G
        binding = G.load_binding(evidence / "final-binding.json")
        require(G.policy_guard.parse(binding_raw) == binding, "whole binding parse identity")
        G.assert_source(candidate, binding)
        result["joined_source"] = join_source_outputs(control, candidate, source, binding_raw, snapshot_raw)
        exact_identity(read_file(evidence / "final-binding.json", FILE_LIMIT), identity(binding_raw))
        exact_identity(read_file(evidence / "final-source-snapshot.json", FILE_LIMIT), identity(snapshot_raw))
        result["binding"], result["snapshot"] = identity(binding_raw), identity(snapshot_raw)
        result["status"] = "COMPLETE_FINAL_SOURCE_CENSUS_NO_NATIVE_ACCEPTANCE"
    except BaseException as exc:
        result["error"] = receipt_error(exc)
    finally:
        result["finished"] = now_text()
        result["interruption_signal"] = INTERRUPTED
        if INTERRUPTED is not None:
            result["status"] = "FAILED"
        write_new(evidence, "census.json", canonical(result))
    return 0 if result["status"] == "COMPLETE_FINAL_SOURCE_CENSUS_NO_NATIVE_ACCEPTANCE" else 1


def phase_command(control, mode):
    require(mode in ("measure", "publish"), "fixed phase command")
    return [str(Path(sys.executable).resolve(strict=True)), "-I", "-B",
            str(control / "census.py"), mode]


def complete_census(control, evidence, source):
    result = parse_json(read_file(evidence / "census.json", SMALL_LIMIT))
    require(result.get("status") == "COMPLETE_FINAL_SOURCE_CENSUS_NO_NATIVE_ACCEPTANCE"
            and result.get("native_acceptance") is False and result.get("official_replay_credit") == 0,
            "complete source-only census required")
    for key in ("manifest", "binding", "target", "candidate", "context", "controller"):
        require(result["source"][key] == source[key], "census/source binding changed: " + key)
    tests_passed(evidence)
    phase = parse_json(read_file(evidence / "census-phase.json", SMALL_LIMIT))
    require(phase.get("schema_version") == 1 and phase.get("phase") == "census-phase"
            and phase.get("status") == "passed" and phase.get("returncode") == 0
            and phase.get("runner_exit_code") == 0 and phase.get("interruption_signal") is None
            and phase.get("argv_exact") is True and phase.get("argv") == phase_command(control, "measure")
            and phase.get("timeout_seconds") == FIXED["bounds"]["measurement_seconds"]
            and phase.get("cwd") == str(control.parent)
            and phase.get("source", {}).get("commit") == source["controller"]["commit"]
            and phase.get("source", {}).get("tree") == source["controller"]["tree"],
            "actual complete outer census phase")
    for key in ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"):
        require(phase["run"].get(key) == source["context"][key], "phase/provider mismatch")
    raw = read_file(evidence / "census-phase.log", SMALL_LIMIT)
    actual = identity(raw)
    log = phase.get("log", {})
    require(log.get("finalization") == "completed" and log.get("file_fsync_succeeded") is True
            and log.get("bytes") == actual["bytes"] and log.get("sha256") == actual["sha256"]
            and log.get("stream_bytes") == actual["bytes"] and log.get("stream_sha256") == actual["sha256"],
            "whole outer phase log")
    for name, output in (("binding", "final-binding.json"), ("snapshot", "final-source-snapshot.json")):
        exact_identity(read_file(evidence / output, FILE_LIMIT), result[name])
    for name in ("seal", "snapshot"):
        record = parse_json(read_file(evidence / (name + ".json"), SMALL_LIMIT))
        require(record == result["commands"][name] and record.get("status") == "PASSED"
                and record.get("returncode") == 0 and record.get("runner_exit_code") == 0
                and record.get("complete_streams") is True and not record.get("timed_out")
                and not record.get("overflow") and record.get("error") is None
                and record.get("interruption_signal") is None, "complete accepted command " + name)
        for role in ("stdout", "stderr"):
            require(record[role]["complete"] is True and record[role]["explicit_prefix"] is False,
                    "command stream completeness")
            exact_identity(read_file(evidence / (name + "." + role), STREAM_LIMIT), record[role]["identity"])
    return result


def split_utf8(raw, maximum=PART_LIMIT):
    require(type(raw) is bytes and type(maximum) is int and maximum >= 4,
            "bounded raw UTF-8 split")
    raw.decode("utf-8", errors="strict")
    pieces = []
    offset = 0
    while offset < len(raw):
        end = min(offset + maximum, len(raw))
        if end < len(raw):
            while end > offset and raw[end] & 0xC0 == 0x80:
                end -= 1
        require(end > offset, "UTF-8 scalar exceeds part bound")
        piece = raw[offset:end]
        piece.decode("utf-8", errors="strict")
        require(len(piece) <= maximum, "part byte bound")
        pieces.append({"offset_bytes": offset, "raw": piece})
        offset = end
    if not raw:
        pieces.append({"offset_bytes": 0, "raw": b""})
    require(b"".join(part["raw"] for part in pieces) == raw, "whole split round trip")
    return pieces


def small_role_limit(name):
    if name == "push-event.json":
        return 1_048_576
    if name in ("seal-exception.json", "snapshot-exception.json", "authorization-failure.json",
                "measure-control-failure.json", "accepted-entry-control-failure.json"):
        return PART_LIMIT
    return SMALL_LIMIT


def capture_capsule(evidence, source, token):
    require(bool(token), "publication credential is absent")
    records = {}
    for name in SMALL_ROLES:
        path = evidence / name
        if path.exists() or path.is_symlink():
            raw = read_file(path, small_role_limit(name))
            require(token.encode("utf-8") not in raw, "credential present before capsule encoding")
            records[name] = {"identity": identity(raw), "encoding": "base64",
                             "complete_body": base64.b64encode(raw).decode("ascii")}
    value = {"schema": SCHEMA + ".capture-capsule.v1", "source": source,
             "records": records, "absent_roles": [name for name in SMALL_ROLES if name not in records],
             "native_acceptance": False, "official_replay_credit": 0,
             "later_external_roles": ["publication.json", "publication-phase.json",
                                      "publication-phase.log", "actual provider terminal/upload/ref observations"],
             "publisher_own_tail_not_in_capsule": True}
    raw = canonical(value)
    require(len(raw) <= FIXED["bounds"]["capsule_bytes"], "complete capsule exceeds bound")
    write_new(evidence, "census-capsule.json", raw, FIXED["bounds"]["capsule_bytes"])
    return raw


def custody_parts(evidence, source, verified, result, capsule, token):
    require(bool(token), "publication credential is absent")
    bodies, objects, part_files = {}, [], []
    for logical_name in (*LARGE_ROLES, "census-capsule.json"):
        path = evidence / logical_name
        if logical_name == "census-capsule.json":
            raw, encoding, complete = capsule, "utf-8", True
        elif not (path.exists() or path.is_symlink()):
            continue
        else:
            maximum = FILE_LIMIT + (0 if verified else 1) if logical_name.endswith(".json") else STREAM_LIMIT
            raw = read_file(path, maximum)
            encoding = "utf-8" if logical_name.endswith(".json") else "base64"
            complete = verified
            if not verified and not logical_name.endswith(".json"):
                name, role = logical_name.split(".")
                command_path = evidence / (name + ".json")
                if command_path.exists():
                    command = parse_json(read_file(command_path, SMALL_LIMIT))
                    observed = command.get(role)
                    if isinstance(observed, dict):
                        exact_identity(raw, observed["identity"])
                        complete = observed.get("complete") is True
        require(token.encode("utf-8") not in raw, "credential present in raw custody data")
        if encoding == "utf-8":
            try:
                raw.decode("utf-8", errors="strict")
                encoded = raw
            except UnicodeDecodeError:
                require(not verified, "successful JSON is not complete UTF-8")
                encoding, encoded = "base64", base64.b64encode(raw)
        else:
            encoded = base64.b64encode(raw)
        # A failed, non-UTF8 output may need more parts; the aggregate and count gates still apply.
        fragments = []
        for part in split_utf8(encoded):
            name = "part-" + str(len(part_files)).zfill(2) + ".utf8"
            pin = identity(part["raw"])
            fragments.append({"path": name, "offset_bytes": part["offset_bytes"], "identity": pin})
            part_files.append(name)
            bodies[name] = part["raw"]
        objects.append({"logical_name": logical_name, "original_identity": identity(raw),
                        "transport_encoding": encoding, "transport_identity": identity(encoded),
                        "complete_original": complete, "explicit_unadmitted_prefix": not complete,
                        "parts": fragments})
    require(len(part_files) <= FIXED["bounds"]["maximum_logical_parts"], "part count exceeds finite bound")
    require(sum(len(raw) for raw in bodies.values()) <= FIXED["bounds"]["custody_input_bytes"],
            "aggregate custody input bound")
    if verified:
        require({x["logical_name"] for x in objects} == set(LARGE_ROLES) | {"census-capsule.json"},
                "successful complete object domain")
        for name, output in (("binding", "final-binding.json"), ("snapshot", "final-source-snapshot.json")):
            obj = next(x for x in objects if x["logical_name"] == output)
            require(obj["original_identity"] == result[name] and obj["complete_original"],
                    "whole successful source output")
    manifest = {"schema": SCHEMA + ".whole-part-manifest.v1", "source": source,
                "status": "COMPLETE_SOURCE_CENSUS" if verified else "FAILURE_PREFIX_CUSTODY",
                "objects": objects, "part_files": part_files, "part_byte_limit": PART_LIMIT,
                "whole_bytes_are_reconstructible": True, "census_admission": verified,
                "measured_counts": result["joined_source"]["counts"] if verified else None,
                "native_acceptance": False, "official_replay_credit": 0,
                "external_closure_required": True}
    raw = canonical(manifest)
    require(len(raw) <= SMALL_LIMIT, "part manifest bound")
    write_new(evidence, "whole-part-manifest.json", raw)
    bodies["whole-part-manifest.json"] = raw
    return bodies, manifest


def publish(control, root, source):
    final = {"schema": SCHEMA + ".publication.v1", "status": "FAILED", "source": source,
             "created_commit": None, "created_tree": None, "created_ref": None,
             "actual_ref_readback": None, "started": now_text(), "error": None,
             "census_validation_error": None, "workflow_terminal": None,
             "final_artifact_upload": None, "native_acceptance": False,
             "publisher_own_tail_not_in_capsule": True}
    token = os.environ.pop("GITHUB_TOKEN", "")
    try:
        require(bool(token), "publication credential is absent")
        verified, result = False, None
        try:
            result = complete_census(control, root, source)
            verified = True
        except BaseException as exc:
            final["census_validation_error"] = receipt_error(exc, token)
        capsule = capture_capsule(root, source, token)
        bodies, manifest = custody_parts(root, source, verified, result, capsule, token)
        request = {"schema": SCHEMA + ".publication-request.v1", "source": source, "target": TARGET_PIN,
                   "census_verified": verified, "whole_part_manifest": identity(bodies["whole-part-manifest.json"]),
                   "body_identities": {name: identity(body) for name, body in bodies.items()},
                   "custody_branch": FIXED["custody_branch"], "fresh_ref_create_only": True, "commit_parents": [],
                   "final_publication": None, "final_upload": None, "final_provider_job": None,
                   "native_acceptance": False, "official_replay_credit": 0, "assembly_or_main_updated": False,
                   "external_closure_required": "Root must read actual terminal provider/upload, exact orphan custody ref/commit/tree and every whole part. The complete successful census, command streams, source controls and phase are inside these saved Git objects. The publisher's own later phase/log/upload are not recursively captured or prerequisites to reconstruct source measurements. No receipt attests its own later publication.",
                   "expected_artifact_name": "final-source-census-" + os.environ["GITHUB_RUN_ID"] + "-1"}
        bodies["publication-request.json"] = canonical(request)
        write_new(root, "publication-request.json", bodies["publication-request.json"])
        require(2 * len(bodies) + 6 <= FIXED["bounds"]["publish_http_calls"],
                "derived HTTP call budget")
        api = API(root, token, lambda: controls(control, root))
        entries = []
        for number, (name, body) in enumerate(sorted(bodies.items()), 1):
            require(len(body) <= PART_LIMIT and token.encode() not in body, "body bound or credential")
            pin = identity(body)
            posted = api.request("data-" + str(number).zfill(2), "POST", "/git/blobs",
                {"encoding": "base64", "content": base64.b64encode(body).decode("ascii")}, seconds=60)
            require(posted.get("sha") == pin["git_blob"], "DATA POST identity")
            got = api.request("data-read-" + str(number).zfill(2), "GET", "/git/blobs/" + pin["git_blob"],
                              cap=JSON_LIMIT, seconds=60)
            require(decode_blob(got, pin, PART_LIMIT) == body, "complete server DATA readback")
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
            {"message": "Retain complete final-candidate source census DATA " + os.environ["GITHUB_RUN_ID"] + "/1",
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
        final["status"] = "COMPLETE_SOURCE_CENSUS_CUSTODY_VERIFIED" if verified else "FAILURE_CUSTODY_REF_VERIFIED"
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
    return 0 if final["status"] == "COMPLETE_SOURCE_CENSUS_CUSTODY_VERIFIED" else 1


def failure_receipt(evidence, command, exc):
    token = os.environ.get("GITHUB_TOKEN", "")
    record = {"schema": SCHEMA + ".control-failure.v1", "status": "FAILED",
              "command": command, "error": receipt_error(exc, token),
              "interruption_signal": INTERRUPTED, "recorded_at": now_text(),
              "failed_argv": None, "failed_returncode": None, "git_streams": {},
              "native_acceptance": False, "official_replay_credit": 0}
    if isinstance(exc, (subprocess.CalledProcessError, subprocess.TimeoutExpired)):
        record["failed_argv"] = exc.cmd
        record["failed_returncode"] = getattr(exc, "returncode", None)
        record["underlying_git_timed_out"] = isinstance(exc, subprocess.TimeoutExpired)
        for role, raw in (("stdout", exc.stdout), ("stderr", exc.stderr)):
            if raw is None:
                continue
            require(type(raw) is bytes, "observed Git stream is not raw bytes")
            require(not token or token.encode() not in raw, "credential in failed Git stream")
            retained = raw[:STREAM_LIMIT]
            record["git_streams"][role] = {"identity": identity(retained), "observed_identity": identity(raw),
                                           "observed_bytes": len(raw), "encoding": "base64",
                                           "complete": len(raw) <= STREAM_LIMIT and not record["underlying_git_timed_out"],
                                           "explicit_prefix": len(raw) > STREAM_LIMIT or record["underlying_git_timed_out"],
                                           "complete_body": base64.b64encode(retained).decode("ascii")}
    name = "authorization-failure.json" if command == "authorize" else command + "-control-failure.json"
    write_new(evidence, name, canonical(record), PART_LIMIT)
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("authorize", "accepted-entry", "measure", "publish"))
    parser.add_argument("--kind", choices=("seal", "snapshot"))
    parser.add_argument("--commit")
    parser.add_argument("--tree")
    args = parser.parse_args()
    values = (args.kind, args.commit, args.tree)
    require(all(value is not None for value in values) if args.command == "accepted-entry"
            else all(value is None for value in values), "fixed command argument domain")
    duration = (FIXED["bounds"]["measurement_seconds"] if args.command == "measure" else
                FIXED["bounds"]["command_seconds"] if args.command == "accepted-entry" else
                FIXED["bounds"]["publication_seconds"] if args.command == "publish" else 45)
    begin_limits(duration, cpu=duration)
    control, candidate, evidence = paths()
    evidence.mkdir(mode=0o700, parents=True, exist_ok=True)
    try:
        minimum = 1800 if args.command == "authorize" else 1260 if args.command == "measure" else 0
        source = controls(control, evidence, minimum_remaining=minimum)
        if args.command == "authorize":
            copy_control_receipts(control, evidence)
            context = {"schema": SCHEMA + ".provider-context.v1", "provider": source["context"],
                       "controller": source["controller"], "candidate": source["candidate"],
                       "source": source["manifest"], "binding": source["binding"],
                       "python": str(Path(sys.executable).resolve(strict=True)),
                       "native_acceptance": False, "official_replay_credit": 0}
            write_new(evidence, "context.json", canonical(context))
            write_new(evidence, "source-validation.json", canonical(source))
            export = Path(os.environ["GITHUB_OUTPUT"])
            no_symlink_path(export)
            require(export.is_file(), "existing provider output file")
            with export.open("a", encoding="utf-8") as stream:
                for key, value in (("candidate_commit", source["candidate"]["commit"]),
                                   ("candidate_tree", source["candidate"]["tree"]),
                                   ("python", context["python"])):
                    require("\n" not in value and "\r" not in value, "single-line provider output")
                    stream.write(key + "=" + value + "\n")
                stream.flush()
                os.fsync(stream.fileno())
            return 0
        if args.command == "accepted-entry":
            tests_passed(evidence)
            require({"commit": args.commit, "tree": args.tree} == source["candidate"],
                    "command candidate differs from genuine INPUT")
            return accepted_entry(control, candidate, evidence, args.kind, args.commit, args.tree)
        if args.command == "measure":
            return measure(control, candidate, evidence, source)
        return publish(control, evidence, source)
    except BaseException as exc:
        try:
            failure_receipt(evidence, args.command, exc)
        except BaseException as failed_receipt:
            print(json.dumps({"status": "FAILED", "failure_receipt_error_type": type(failed_receipt).__name__}),
                  file=sys.stderr)
        print(json.dumps({"status": "FAILED", "command": args.command, "error_type": type(exc).__name__}),
              file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
