#!/usr/bin/env python3
"""DATA-only, Root-bound single-original-ZIP custody. No target tool is invoked."""
import argparse
import ast
import base64
import calendar
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import signal
import ssl
import stat
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
import zlib

REPOSITORY = "taco-jpg/p196-algorithm"
REPOSITORY_ID = 1417407400
PARENT = "e21a7af20d4d9dc9dd2721a12c7fcb6b83fa0439"
CURRENT_EXECUTOR, CURRENT_FENCE = "301", 23
BRANCH = RUN_ID = ATTEMPT = JOB_ID = CONTROLLER = SOURCE_CANDIDATE = None
NATIVE_BRANCH = ARTIFACT_ID = ARTIFACT_NAME = ZIP_BYTES = ZIP_SHA256 = ARTIFACT_CREATED = None
INPUT = None
OPAQUE_BACKUP = None
OPAQUE_BACKUP_DIRECTORY = "p196-opaque-original-artifact-backup"
OPAQUE_BACKUP_EXPIRY_MARGIN = 86400 + 20 * 60
WORK_SECONDS, TOTAL_SECONDS = 480, 660
MAX_EXPANDED, MAX_MEMBER, MAX_ENTRIES = 32 * 1024**2, 16 * 1024**2, 128
MAX_ARCHIVE = 8 * 1024**2  # Preserve the original compressed-ZIP acquisition bound.
EXPECTED_REGULAR = None  # Observed at intake; no predecessor member count is reused.
MAX_JSON, MAX_COMMAND, CHUNK = 2 * 1024**2, 1024**2, 64 * 1024
MIN_FREE = 256 * 1024**2
FULL_EXPANDED = 64 * 1024**2
FRONTIER_KIND = "frontier-native-git-transaction"
FRONTIER_EXPANDED, FRONTIER_REGULAR_MEMBERS, FRONTIER_ASSEMBLY_FENCE = 8 * 1024**2, 33, 21
ZIP_PART_BYTES = 1024**2
ACTIVE_REGULAR_MEMBERS = EXPECTED_REGULAR
ACTIVE_MAX_EXPANDED, ACTIVE_BACKUP_BYTES, ACTIVE_MIN_FREE = MAX_EXPANDED, 2 * MAX_EXPANDED, MIN_FREE
WORKFLOW = ".github/workflows/original-evidence-custody.yml"
SOURCE = "controls/collect_native_zip.py"
REQUEST = "controls/request.json"
MANIFEST = "controls/source-manifest.json"
REVIEW = "controls/independent-source-review.json"
TEST = "controls/test_original_custody.py"
CONTROL_PATHS = {WORKFLOW, SOURCE, REQUEST, MANIFEST, REVIEW, TEST}
API_ROOT = "https://api.github.com/repos/" + REPOSITORY
ZIP_ENDPOINT = None
METADATA_ENDPOINTS = ()
SECRET_PATTERN = re.compile(rb"(?:\bgh[pousr]_[A-Za-z0-9]{20,}|\bgithub_pat_[A-Za-z0-9_]{20,}|[?&](?:sig|X-Amz-Signature)=[^&\s\"'<>]+)", re.I)
ALLOWED_DOWNLOAD_SUFFIXES = (".blob.core.windows.net", ".actions.githubusercontent.com")
ALLOWED_REVIEWERS = ("/root",)

class Stop(Exception):
    pass

def require(condition, code):
    if not condition:
        raise Stop(code)

def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()}

def encode(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=True) + "\n").encode("utf-8")

def opaque_backup_contract(value):
    """Bind an optional same-access artifact copy; this is never a Git export."""
    capability = value["opaque_original_backup"]
    if capability is None:
        return None
    artifact = value["artifact"]
    expected = {
        "schema": "p196.native-original-zip.same-access-backup-authorization.v1",
        "enabled": True,
        "repository": REPOSITORY,
        "original_run_id": value["run_id"],
        "original_attempt": value["attempt"],
        "original_artifact_id": artifact["id"],
        "original_artifact_bytes": artifact["bytes"],
        "original_artifact_sha256": artifact["sha256"],
        "destination_artifact": "p196-opaque-original-" + str(value["run_id"]) + "-" + str(artifact["id"]),
        "access_classification": "SAME_PUBLIC_REPOSITORY_SIGNED_IN_READ_ACCESS",
        "member_validation_status": "UNVALIDATED_ORIGINAL_ARCHIVE",
        "git_export_authorized": False,
        "native_acceptance_authorized": False,
    }
    require(isinstance(capability, dict)
            and set(capability) == set(expected) | {"original_expires_at", "retention_days", "root_authorization_reference"},
            "OPAQUE_BACKUP_EXACT_FIELDS")
    for key, item in expected.items():
        require(type(capability[key]) is type(item) and capability[key] == item,
                "OPAQUE_BACKUP_BINDING_" + key.upper())
    reference = capability["root_authorization_reference"]
    require(isinstance(reference, str) and 0 < len(reference) <= 512
            and all(32 <= ord(c) <= 126 for c in reference), "OPAQUE_BACKUP_ROOT_REFERENCE")
    expiry = capability["original_expires_at"]
    require(isinstance(expiry, str)
            and re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z", expiry),
            "OPAQUE_BACKUP_ORIGINAL_EXPIRY")
    expiry_seconds = calendar.timegm(time.strptime(expiry, "%Y-%m-%dT%H:%M:%SZ"))
    days = capability["retention_days"]
    require(type(days) is int and 1 <= days <= 90, "OPAQUE_BACKUP_RETENTION_DAYS")
    # Reserve the full unchanged 20-minute job plus one conservative UTC day.
    require(time.time() + days * 86400 + OPAQUE_BACKUP_EXPIRY_MARGIN <= expiry_seconds,
            "OPAQUE_BACKUP_RETENTION_EXCEEDS_ORIGINAL_EXPIRY")
    return capability

def capacity_profile(request, value, opaque_backup):
    """Select one exact Root-bound DATA envelope; no original request is made here.

    Absent limits retain the historical synthetic-fixture default. Production
    validate_inputs still requires the complete exact limits object.
    """
    legacy = {"expanded_bytes": MAX_EXPANDED, "member_bytes": MAX_MEMBER,
              "entries": MAX_ENTRIES, "regular_members": EXPECTED_REGULAR,
              "work_seconds": WORK_SECONDS, "total_seconds": TOTAL_SECONDS}
    limits = request.get("limits")
    if value.get("evidence_kind") == FRONTIER_KIND:
        frontier = {**legacy, "expanded_bytes": FRONTIER_EXPANDED,
                    "regular_members": FRONTIER_REGULAR_MEMBERS}
        require(limits == frontier, "FRONTIER_PROFILE_EXACT")
        require(opaque_backup is not None, "FRONTIER_REQUIRES_OPAQUE_ORIGINAL")
        return FRONTIER_EXPANDED, 2 * MAX_EXPANDED, MIN_FREE
    if limits is None or limits == legacy:
        return MAX_EXPANDED, 2 * MAX_EXPANDED, MIN_FREE
    full = {**legacy, "expanded_bytes": FULL_EXPANDED}
    require(limits == full, "CAPACITY_PROFILE_EXACT")
    require(value.get("evidence_kind") == "native-full"
            and opaque_backup is not None, "FULL_CAPACITY_REQUIRES_OPAQUE_ORIGINAL")
    return FULL_EXPANDED, 2 * FULL_EXPANDED, 2 * MIN_FREE

def bind_input(request):
    """Validate bounded DATA before deriving endpoints; independent review binds its exact bytes."""
    global INPUT, OPAQUE_BACKUP, BRANCH, RUN_ID, ATTEMPT, JOB_ID, CONTROLLER, SOURCE_CANDIDATE
    global NATIVE_BRANCH, ARTIFACT_ID, ARTIFACT_NAME, ZIP_BYTES, ZIP_SHA256, ARTIFACT_CREATED
    global ZIP_ENDPOINT, METADATA_ENDPOINTS
    global ACTIVE_MAX_EXPANDED, ACTIVE_BACKUP_BYTES, ACTIVE_MIN_FREE, ACTIVE_REGULAR_MEMBERS
    value = request.get("input")
    required = {"evidence_kind", "source_candidate", "source_tree", "run_id", "attempt",
                "job_id", "job_name", "controller", "head_branch", "run_conclusion",
                "job_conclusion", "expected_steps", "artifact", "prior_evidence", "opaque_original_backup"}
    require(isinstance(value, dict) and set(value) == required, "INPUT_EXACT_FIELDS")
    for key in ("run_id", "job_id", "attempt"):
        require(type(value[key]) is int and 0 < value[key] < 10**20, "INPUT_NUMERIC_ID")
    require(value["attempt"] == 1, "INPUT_FIRST_ATTEMPT")
    for key in ("source_candidate", "source_tree", "controller"):
        require(isinstance(value[key], str) and re.fullmatch("[0-9a-f]{40}", value[key]), "INPUT_GIT_ID")
    require(value["evidence_kind"] in ("native-delta", "documentation-language", "maintenance-regressions", "source-reference-diagnostics", "native-full", FRONTIER_KIND), "INPUT_KIND")
    require(isinstance(value["job_name"], str)
            and re.fullmatch("[A-Za-z0-9][A-Za-z0-9_-]{0,79}", value["job_name"]), "INPUT_JOB_NAME")
    branch = value["head_branch"]
    require(isinstance(branch, str) and re.fullmatch("[A-Za-z0-9][A-Za-z0-9._/-]{0,199}", branch)
            and ".." not in branch and "//" not in branch and not branch.endswith(("/", ".")), "INPUT_PRODUCER_BRANCH")
    require(value["run_conclusion"] in ("success", "failure")
            and value["job_conclusion"] in ("success", "failure"), "INPUT_CONCLUSIONS")
    steps = value["expected_steps"]
    require(isinstance(steps, list) and 0 < len(steps) <= 32, "INPUT_STEP_BOUND")
    names = set()
    for step in steps:
        require(isinstance(step, dict) and set(step) == {"name", "conclusion"}, "INPUT_STEP_FIELDS")
        name = step["name"]
        require(isinstance(name, str) and 0 < len(name) <= 200
                and all(32 <= ord(c) <= 126 for c in name) and name not in names, "INPUT_STEP_NAME")
        names.add(name)
        require(step["conclusion"] in ("success", "failure", "skipped", "cancelled", "timed_out"), "INPUT_STEP_CONCLUSION")
    artifact = value["artifact"]
    require(isinstance(artifact, dict) and set(artifact) == {"id", "name", "bytes", "sha256", "created_at"}, "INPUT_ARTIFACT_FIELDS")
    require(type(artifact["id"]) is int and 0 < artifact["id"] < 10**20
            and type(artifact["bytes"]) is int and 0 < artifact["bytes"] <= MAX_ARCHIVE, "INPUT_ARTIFACT_BOUND")
    require(isinstance(artifact["name"], str)
            and re.fullmatch("[A-Za-z0-9][A-Za-z0-9._-]{0,199}", artifact["name"]), "INPUT_ARTIFACT_NAME")
    require(isinstance(artifact["sha256"], str) and re.fullmatch("[0-9a-f]{64}", artifact["sha256"]), "INPUT_ARTIFACT_SHA")
    require(isinstance(artifact["created_at"], str)
            and re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z", artifact["created_at"]), "INPUT_ARTIFACT_CREATED")
    evidence = value["prior_evidence"]
    require(isinstance(evidence, list) and 0 < len(evidence) <= 4, "INPUT_PRIOR_EVIDENCE")
    for descriptor in evidence:
        require(isinstance(descriptor, dict) and set(descriptor) == {"role", "bytes", "sha256", "git_blob"}, "INPUT_PRIOR_FIELDS")
        require(isinstance(descriptor["role"], str) and re.fullmatch("[a-z][a-z0-9_-]{0,79}", descriptor["role"])
                and type(descriptor["bytes"]) is int and 0 < descriptor["bytes"] <= MAX_JSON
                and isinstance(descriptor["sha256"], str) and re.fullmatch("[0-9a-f]{64}", descriptor["sha256"])
                and isinstance(descriptor["git_blob"], str) and re.fullmatch("[0-9a-f]{40}", descriptor["git_blob"]), "INPUT_PRIOR_IDENTITY")
    OPAQUE_BACKUP = opaque_backup_contract(value)
    ACTIVE_MAX_EXPANDED, ACTIVE_BACKUP_BYTES, ACTIVE_MIN_FREE = capacity_profile(request, value, OPAQUE_BACKUP)
    ACTIVE_REGULAR_MEMBERS = FRONTIER_REGULAR_MEMBERS if value["evidence_kind"] == FRONTIER_KIND else EXPECTED_REGULAR
    INPUT = value
    RUN_ID, ATTEMPT, JOB_ID = value["run_id"], value["attempt"], value["job_id"]
    CONTROLLER, SOURCE_CANDIDATE = value["controller"], value["source_candidate"]
    NATIVE_BRANCH = value["head_branch"]
    ARTIFACT_ID, ARTIFACT_NAME = artifact["id"], artifact["name"]
    ZIP_BYTES, ZIP_SHA256, ARTIFACT_CREATED = artifact["bytes"], artifact["sha256"], artifact["created_at"]
    suffix = "-frontier-originals-control1" if value["evidence_kind"] == FRONTIER_KIND else "-full-originals-control1"
    BRANCH = "maintenance/subject-migration-evidence-custody-" + str(RUN_ID) + "-" + str(ARTIFACT_ID) + suffix
    ZIP_ENDPOINT = API_ROOT + "/actions/artifacts/" + str(ARTIFACT_ID) + "/zip"
    METADATA_ENDPOINTS = (
        API_ROOT + "/actions/runs/" + str(RUN_ID) + "/attempts/" + str(ATTEMPT),
        API_ROOT + "/actions/jobs/" + str(JOB_ID),
        API_ROOT + "/actions/artifacts/" + str(ARTIFACT_ID),
    )

def require_first_update_event(event, head):
    """Require the one exact existing-branch transition before any Git or original read."""
    require(isinstance(event, dict) and isinstance(head, str)
            and re.fullmatch("[0-9a-f]{40}", head) and head != PARENT
            and event.get("created") is False
            and event.get("deleted") is False
            and event.get("forced") is False
            and event.get("before") == PARENT
            and event.get("after") == head
            and event.get("ref") == "refs/heads/" + BRANCH
            and isinstance(event.get("repository"), dict)
            and event["repository"].get("full_name") == REPOSITORY,
            "FIRST_UPDATE_CONTEXT")

def stable(st):
    return (st.st_dev, st.st_ino, st.st_mode, st.st_uid, st.st_gid,
            st.st_size, st.st_mtime_ns, st.st_ctime_ns)

def read_regular(path, limit):
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and not path.is_symlink(), "READ_NOT_REGULAR")
    require(before.st_size <= limit, "READ_LIMIT")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        require(stable(os.fstat(fd)) == stable(before), "READ_OPEN_CHANGED")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            data = stream.read(limit + 1)
        require(len(data) == before.st_size and len(data) <= limit, "READ_EXTENT")
        require(stable(os.fstat(fd)) == stable(before) == stable(path.lstat()), "READ_CHANGED")
        return data
    finally:
        os.close(fd)

def parents_under(root, path):
    require(path.is_relative_to(root) and path != root, "OUTPUT_OUTSIDE_ROOT")
    current = root
    for part in path.relative_to(root).parts[:-1]:
        require(part not in ("", ".", ".."), "OUTPUT_COMPONENT")
        current = current / part
        try:
            current.mkdir(mode=0o700)
        except FileExistsError:
            pass
        observed = current.lstat()
        require(stat.S_ISDIR(observed.st_mode) and not current.is_symlink()
                and observed.st_uid == os.getuid(), "OUTPUT_PARENT_UNSAFE")

def write_new(root, path, data, mode=0o644):
    parents_under(root, path)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, mode)
    try:
        with os.fdopen(fd, "wb", closefd=False) as stream:
            stream.write(data)
            stream.flush()
            os.fsync(fd)
        os.fchmod(fd, mode)
    finally:
        os.close(fd)
    require(read_regular(path, len(data)) == data, "NEW_FILE_READBACK")
    return {"path": str(path), "mode": format(mode, "04o"), **identity(data)}

def write_json(root, path, value):
    return write_new(root, path, encode(value))

def no_secrets(data, token):
    require(not token or token.encode("utf-8") not in data, "PRIVATE_TOKEN_DETECTED")
    require(not token or base64.b64encode(("x-access-token:" + token).encode("utf-8")) not in data, "PRIVATE_ENCODED_TOKEN_DETECTED")
    require(SECRET_PATTERN.search(data) is None, "PRIVATE_URL_OR_TOKEN_DETECTED")

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        return None

class Collector:
    def __init__(self, request_path, manifest_path, output):
        self.started = time.monotonic()
        self.work_end = self.started + WORK_SECONDS
        self.total_end = self.started + TOTAL_SECONDS
        self.claim = None
        self.final_commit = None
        self.original_zip_gets = self.delivery_gets = self.metadata_gets = 0
        self.git_push_attempts = self.command_number = 0
        self.command_records, self.member_rows = [], []
        self.zip_identity = None
        self.opaque_original_backup = None
        self.completed_zip_privacy_check = False
        self.capture_passed = False
        self.privacy_passed = True
        self.error = None
        self.token = os.environ.get("GITHUB_TOKEN", "")
        require(self.token and "\n" not in self.token and "\r" not in self.token, "MISSING_TOKEN")
        self.workspace = Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True)
        runner_temp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
        require(output.is_absolute() and output.parent.resolve(strict=True) == runner_temp, "OUTPUT_LOCATION")
        require(output.name == "p196-original-evidence-custody", "OUTPUT_NAME")
        require(not output.exists() and not output.is_symlink(), "OUTPUT_NOT_ABSENT")
        output.mkdir(mode=0o700)
        self.output = output
        self.retained = self.workspace / "retained"
        require(not self.retained.exists() and not self.retained.is_symlink(), "RETAINED_NOT_ABSENT")
        self.retained.mkdir(mode=0o700)
        self.request_path, self.manifest_path = request_path, manifest_path
        self.request_raw = read_regular(request_path, MAX_JSON)
        self.manifest_raw = read_regular(manifest_path, MAX_JSON)
        self.request, self.manifest = json.loads(self.request_raw), json.loads(self.manifest_raw)
        bind_input(self.request)
        self.context = ssl.create_default_context()
        require(self.context.check_hostname and self.context.verify_mode == ssl.CERT_REQUIRED, "TLS_UNVERIFIED")
        self.context.minimum_version = ssl.TLSVersion.TLSv1_2
        self.opener = urllib.request.build_opener(urllib.request.ProxyHandler({}),
            NoRedirect(), urllib.request.HTTPSHandler(context=self.context))
        self.git_env = {k: os.environ[k] for k in ("PATH", "LANG", "LC_ALL", "TMPDIR", "SYSTEMROOT") if k in os.environ}
        self.git_env.update({"GIT_TERMINAL_PROMPT": "0", "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_ATTR_NOSYSTEM": "1",
            "GIT_CONFIG_COUNT": "1",
            "GIT_CONFIG_KEY_0": "http.https://github.com/.extraheader",
            "GIT_CONFIG_VALUE_0": "AUTHORIZATION: basic " + base64.b64encode(("x-access-token:" + self.token).encode()).decode(),
            "GIT_AUTHOR_NAME": "P196 custody collector", "GIT_AUTHOR_EMAIL": "custody@users.noreply.github.com",
            "GIT_COMMITTER_NAME": "P196 custody collector", "GIT_COMMITTER_EMAIL": "custody@users.noreply.github.com"})

    def remaining(self, final=False):
        value = (self.total_end if final else self.work_end) - time.monotonic()
        require(value > 0, "DEADLINE")
        return value

    def checkpoint(self, name, value):
        return write_json(self.output, self.output / name, value)

    def git(self, args, timeout=60, final=False, input_data=None, index=None):
        allowed = {"rev-parse", "cat-file", "ls-tree", "ls-remote", "config", "read-tree",
                   "add", "write-tree", "commit-tree", "push", "diff-tree"}
        require(args and args[0] in allowed, "GIT_COMMAND_SCOPE")
        require(not any(x.startswith("--force") or x.startswith("+") for x in args), "FORCE_FORBIDDEN")
        env = dict(self.git_env)
        if index is not None:
            env["GIT_INDEX_FILE"] = str(index)
        number = self.command_number
        self.command_number += 1
        stdout_path = self.output / "commands" / ("%03d.stdout" % number)
        stderr_path = self.output / "commands" / ("%03d.stderr" % number)
        parents_under(self.output, stdout_path)
        argv = ["git", "-c", "core.hooksPath=/dev/null", "-c", "core.fsmonitor=false",
                "-c", "core.autocrlf=false", "-c", "core.safecrlf=false",
                "-c", "submodule.recurse=false", "-C", str(self.workspace)] + args
        started = time.monotonic()
        deadline = started + min(timeout, self.remaining(final))
        result = None
        with open(stdout_path, "xb") as out, open(stderr_path, "xb") as err:
            process = subprocess.Popen(argv, stdin=subprocess.PIPE if input_data is not None else subprocess.DEVNULL,
                stdout=out, stderr=err, env=env, start_new_session=True)
            try:
                if input_data is not None:
                    process.stdin.write(input_data)
                    process.stdin.close()
                while process.poll() is None:
                    if time.monotonic() >= deadline or os.fstat(out.fileno()).st_size > MAX_COMMAND or os.fstat(err.fileno()).st_size > MAX_COMMAND:
                        os.killpg(process.pid, signal.SIGTERM)
                        try:
                            process.wait(timeout=5)
                        except subprocess.TimeoutExpired:
                            os.killpg(process.pid, signal.SIGKILL)
                            process.wait(timeout=5)
                        raise Stop("GIT_DEADLINE_OR_OUTPUT_BOUND")
                    time.sleep(0.05)
                result = process.returncode
            finally:
                if process.poll() is None:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait(timeout=5)
                out.flush()
                err.flush()
                os.fsync(out.fileno())
                os.fsync(err.fileno())
        stdout, stderr = read_regular(stdout_path, MAX_COMMAND), read_regular(stderr_path, MAX_COMMAND)
        no_secrets(stdout, self.token)
        no_secrets(stderr, self.token)
        self.command_records.append({"argv": argv, "exit_code": result,
            "elapsed_seconds": time.monotonic() - started,
            "stdout": {"path": str(stdout_path), **identity(stdout)},
            "stderr": {"path": str(stderr_path), **identity(stderr)}})
        require(result == 0, "GIT_NONZERO")
        return stdout

    def remote_head(self, final=False):
        data = self.git(["ls-remote", "--exit-code", "origin", "refs/heads/" + BRANCH], final=final)
        lines = data.decode("ascii").splitlines()
        require(len(lines) == 1, "REMOTE_REF_COUNT")
        pieces = lines[0].split("\t")
        require(len(pieces) == 2 and pieces[1] == "refs/heads/" + BRANCH
                and re.fullmatch("[0-9a-f]{40}", pieces[0]), "REMOTE_REF_FORMAT")
        return pieces[0]

    def publish_commit(self, parent, message, claim_only=False, final=False):
        require(self.remote_head(final) == parent, "REMOTE_EXPECTED_HEAD_CHANGED")
        index = self.output / ("claim.index" if claim_only else "delivery.index")
        require(not index.exists(), "INDEX_NOT_FRESH")
        self.git(["read-tree", parent], final=final, index=index)
        path = "retained/request-1/intent.json" if claim_only else "retained"
        self.git(["add", "--", path], final=final, index=index)
        tree = self.git(["write-tree"], final=final, index=index).decode().strip()
        require(re.fullmatch("[0-9a-f]{40}", tree), "TREE_ID")
        commit = self.git(["commit-tree", tree, "-p", parent],
            input_data=message.encode("utf-8") + b"\n", final=final).decode().strip()
        require(re.fullmatch("[0-9a-f]{40}", commit), "COMMIT_ID")
        raw_commit = self.git(["cat-file", "commit", commit], final=final)
        header = raw_commit.split(b"\n\n", 1)[0].splitlines()
        require([x[7:].decode() for x in header if x.startswith(b"parent ")] == [parent], "COMMIT_PARENT")
        changed = self.git(["diff-tree", "--no-commit-id", "--name-only", "-r", "-z", parent, commit], final=final)
        changed_paths = [x.decode("utf-8") for x in changed.split(b"\0") if x]
        require(changed_paths and all(x.startswith("retained/") for x in changed_paths), "COMMIT_SCOPE")
        if claim_only:
            require(changed_paths == ["retained/request-1/intent.json"], "CLAIM_SCOPE")
        committed_rows = []
        for row in self.git(["ls-tree", "-r", "-z", commit], final=final).split(b"\0"):
            if not row:
                continue
            metadata, raw_path = row.split(b"\t", 1)
            mode, kind, blob = metadata.decode("ascii").split(" ")
            path = raw_path.decode("utf-8")
            require(mode == "100644" and kind == "blob"
                    and (path in CONTROL_PATHS or path.startswith("retained/")), "COMMITTED_TREE_SCOPE")
            require(not path.endswith(f"original-{ARTIFACT_ID}.zip.prefix")
                    and not path.endswith("failed-original-prefix.bin"), "PRIVATE_PREFIX_IN_COMMIT")
            if path.endswith(f"original-{ARTIFACT_ID}.zip"):
                require(self.completed_zip_privacy_check, "ZIP_PRIVACY_NOT_COMPLETE")
            data = read_regular(self.workspace / path, MAX_MEMBER)
            no_secrets(data, self.token)
            require(identity(data)["git_blob"] == blob, "COMMITTED_BYTES_DIFFER")
            committed_rows.append({"path": path, "mode": mode, **identity(data)})
        require(CONTROL_PATHS.issubset({r["path"] for r in committed_rows}), "COMMITTED_CONTROLS_MISSING")
        self.checkpoint("claim-tree-readback.json" if claim_only else "data-tree-readback.json",
                        {"commit": commit, "parent": parent, "rows": committed_rows,
                         "all_complete_local_bytes_match_Git_objects": True})
        require(self.remote_head(final) == parent, "PREPUSH_HEAD_CHANGED")
        print(("claim_commit_candidate=" if claim_only else "data_commit_candidate=") + commit, flush=True)
        self.git_push_attempts += 1
        self.git(["push", "--porcelain", "--atomic", "origin", commit + ":refs/heads/" + BRANCH], timeout=90, final=final)
        require(self.remote_head(final) == commit, "PUSH_READBACK")
        if not claim_only:
            print("final_custody_commit=" + commit, flush=True)
        return commit

    def validate_inputs(self):
        r, m = self.request, self.manifest
        require(r.get("schema") == "p196.native-original-zip-custody.request.v2"
                and r.get("enabled") is True, "REQUEST_DISABLED_OR_SCHEMA")
        expected = {"repository": REPOSITORY, "branch": BRANCH, "control_parent": PARENT,
            "limits": {"expanded_bytes": ACTIVE_MAX_EXPANDED, "member_bytes": MAX_MEMBER,
                       "entries": MAX_ENTRIES, "regular_members": ACTIVE_REGULAR_MEMBERS,
                       "work_seconds": WORK_SECONDS, "total_seconds": TOTAL_SECONDS}}
        require(set(r) == {"schema", "enabled", "repository", "branch", "control_parent",
                           "input", "limits", "authorization", "independent_source_review"}, "REQUEST_EXACT_FIELDS")
        for key, value in expected.items():
            require(r.get(key) == value, "REQUEST_PIN_" + key.upper())
        authorization = r.get("authorization")
        require(isinstance(authorization, dict)
                and authorization.get("authorizer_task") == "/root"
                and authorization.get("action") == "COLLECT_SINGLE_ORIGINAL_ZIP_DATA_ONLY"
                and authorization.get("original_zip_prior_acquisitions") == 0
                and authorization.get("maximum_original_zip_acquisitions") == 1
                and authorization.get("current_executor") == CURRENT_EXECUTOR
                and authorization.get("current_fence") == CURRENT_FENCE
                and isinstance(authorization.get("reference"), str)
                and bool(authorization["reference"].strip()), "ROOT_AUTHORIZATION")
        if INPUT["evidence_kind"] == FRONTIER_KIND:
            require(type(authorization.get("assembly_fence")) is int
                    and authorization["assembly_fence"] == FRONTIER_ASSEMBLY_FENCE,
                    "FRONTIER_ASSEMBLY_AUTHORIZATION")
        require(m.get("schema") == "p196.native-original-zip-custody.control-manifest.v1"
                and m.get("activation") == "ROOT_BOUND_AFTER_INDEPENDENT_REVIEW", "MANIFEST_UNBOUND")
        require(set(m.get("files", {})) == CONTROL_PATHS - {MANIFEST}, "MANIFEST_EXACT_FILES")
        self.control_identities = {}
        for path, descriptor in m["files"].items():
            data = read_regular(self.workspace / path, MAX_JSON)
            require(identity(data) == descriptor, "CONTROL_BODY_PIN")
            self.control_identities[path] = identity(data)
        require(self.request_path == self.workspace / REQUEST
                and self.manifest_path == self.workspace / MANIFEST
                and Path(__file__).resolve(strict=True) == self.workspace / SOURCE, "FIXED_SOURCE_PATHS")
        review_raw = read_regular(self.workspace / REVIEW, MAX_JSON)
        require(r.get("independent_source_review") == identity(review_raw), "REVIEW_DESCRIPTOR")
        review = json.loads(review_raw)
        require(review.get("schema") == "p196.native-original-zip-custody.independent-source-review.v2"
                and review.get("status") == "PASS" and review.get("purpose") == "SOURCE_CONTROL"
                and review.get("reviewer_task") in ALLOWED_REVIEWERS
                and review.get("actual_source_read") is True
                and review.get("native_acceptance_claimed") is False
                and bool(review.get("evidence")), "INDEPENDENT_REVIEW")
        require(review.get("subject") == {"source": self.control_identities[SOURCE],
                "workflow": self.control_identities[WORKFLOW],
                "tests": self.control_identities[TEST],
                "input": identity(encode(INPUT))}, "REVIEW_SOURCE_AND_INPUT_SUBJECT")
        ast.parse(read_regular(self.workspace / SOURCE, MAX_JSON).decode("utf-8"), filename=SOURCE)
        require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
                and os.environ.get("GITHUB_EVENT_NAME") == "push"
                and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH
                and os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "WORKFLOW_CONTEXT")
        event = json.loads(read_regular(Path(os.environ["GITHUB_EVENT_PATH"]), MAX_JSON))
        self.head = os.environ.get("GITHUB_SHA", "")
        require_first_update_event(event, self.head)
        require(self.git(["rev-parse", "HEAD"]).decode().strip() == self.head, "CHECKOUT_HEAD")
        commit = self.git(["cat-file", "commit", self.head])
        parents = [x[7:].decode() for x in commit.split(b"\n\n", 1)[0].splitlines() if x.startswith(b"parent ")]
        require(parents == [PARENT], "ISOLATED_CONTROL_PARENT")
        entries = {}
        for row in self.git(["ls-tree", "-r", "-z", self.head]).split(b"\0"):
            if not row:
                continue
            metadata, path = row.split(b"\t", 1)
            mode, kind, blob = metadata.decode("ascii").split(" ")
            name = path.decode("utf-8")
            require(name not in entries and mode == "100644" and kind == "blob", "ISOLATED_TREE_TYPE")
            entries[name] = blob
        require(set(entries) == CONTROL_PATHS, "ISOLATED_SIX_FILE_TREE")
        for name in CONTROL_PATHS:
            require(identity(read_regular(self.workspace / name, MAX_JSON))["git_blob"] == entries[name], "ISOLATED_TREE_BLOB")
        origin = self.git(["config", "--get", "remote.origin.url"]).decode().strip()
        require(origin in ("https://github.com/" + REPOSITORY, "https://github.com/" + REPOSITORY + ".git"), "CLEAN_ORIGIN")
        git_dir = self.git(["rev-parse", "--absolute-git-dir"]).decode().strip()
        require(not (Path(git_dir) / "info" / "attributes").exists(), "LOCAL_ATTRIBUTES_FORBIDDEN")
        require(shutil.disk_usage(self.output).free >= ACTIVE_MIN_FREE
                and shutil.disk_usage(self.workspace).free >= ACTIVE_MIN_FREE, "DISK_HEADROOM")
        require(self.remote_head() == self.head, "INITIAL_EXACT_BRANCH_HEAD")
        self.checkpoint("validated-inputs.json", {"request": identity(self.request_raw),
            "manifest": identity(self.manifest_raw), "controls": self.control_identities,
            "control_commit": self.head, "parent": PARENT, "branch": BRANCH,
            "collector_run_id": os.environ["GITHUB_RUN_ID"],
            "collector_attempt": 1, "native_acceptance_claimed": False})

    def check_sources(self):
        for path, descriptor in self.control_identities.items():
            require(identity(read_regular(self.workspace / path, MAX_JSON)) == descriptor, "SOURCE_CHANGED")
        require(read_regular(self.manifest_path, MAX_JSON) == self.manifest_raw, "MANIFEST_CHANGED")

    def durable_claim(self):
        self.check_sources()
        intent = {"schema": "p196.native-original-zip-custody.durable-intent.v1",
            "status": "INTENT_ONLY_NO_ORIGINAL_ZIP_GET_YET", "request_number": 1,
            "repository": REPOSITORY, "branch": BRANCH, "expected_parent": self.head,
            "request": identity(self.request_raw), "manifest": identity(self.manifest_raw),
            "source": self.control_identities[SOURCE], "native_run": RUN_ID, "attempt": ATTEMPT,
            "job": JOB_ID, "controller": CONTROLLER, "source_candidate": SOURCE_CANDIDATE,
            "artifact": INPUT["artifact"], "input": identity(encode(INPUT)), "original_zip_gets": 0,
            "maximum_original_zip_gets": 1, "native_acceptance_claimed": False,
            "collector_run_id": os.environ["GITHUB_RUN_ID"], "collector_attempt": 1}
        write_json(self.retained, self.retained / "request-1" / "intent.json", intent)
        self.claim = self.publish_commit(self.head, "Reserve one Root-bound original evidence ZIP acquisition", claim_only=True)
        self.checkpoint("durable-claim.json", {"claim_commit": self.claim, "parent": self.head,
            "branch": BRANCH, "remote_readback": "EXACT", "original_zip_gets": 0})
        print("durable_claim_commit=" + self.claim, flush=True)

    def open_once(self, url, authenticated):
        self.remaining()
        headers = {"Accept": "application/vnd.github+json" if authenticated else "application/octet-stream",
                   "Accept-Encoding": "identity", "User-Agent": "p196-original-zip-custody"}
        if authenticated:
            require(url in METADATA_ENDPOINTS or url == ZIP_ENDPOINT, "API_ENDPOINT_SCOPE")
            headers["Authorization"] = "Bearer " + self.token
            headers["X-GitHub-Api-Version"] = "2026-03-10"
        else:
            parts = urllib.parse.urlsplit(url)
            require(parts.scheme == "https" and parts.port in (None, 443)
                    and parts.username is None and parts.password is None and not parts.fragment
                    and parts.hostname is not None and re.fullmatch("[a-z0-9.-]+", parts.hostname)
                    and any(parts.hostname.endswith(suffix) for suffix in ALLOWED_DOWNLOAD_SUFFIXES)
                    and not any(ord(c) < 32 or ord(c) == 127 for c in url), "DELIVERY_URL_SCOPE")
        request = urllib.request.Request(url, headers=headers, method="GET")
        try:
            return self.opener.open(request, timeout=min(30, self.remaining()))
        except urllib.error.HTTPError as error:
            return error

    def fresh_metadata(self):
        require(self.claim is not None, "NO_DURABLE_CLAIM")
        values = []
        for index, url in enumerate(METADATA_ENDPOINTS):
            self.metadata_gets += 1
            response = self.open_once(url, True)
            try:
                self.checkpoint("metadata-http-%02d.json" % index, {"http_status": response.code, "endpoint": url})
                require(response.code == 200, "METADATA_HTTP_STATUS")
                require(response.headers.get("Content-Encoding", "identity") == "identity", "METADATA_ENCODING")
                data = response.read(MAX_JSON + 1)
                require(len(data) <= MAX_JSON, "METADATA_SIZE")
            finally:
                response.close()
            no_secrets(data, self.token)
            value = json.loads(data)
            write_new(self.retained, self.retained / "request-1" / "metadata" / ("%02d.json" % index), data)
            values.append(value)
        run, job, artifact = values
        require(run.get("id") == RUN_ID and run.get("run_attempt") == ATTEMPT
                and run.get("head_sha") == CONTROLLER and run.get("head_branch") == NATIVE_BRANCH
                and run.get("status") == "completed" and run.get("conclusion") == INPUT["run_conclusion"]
                and run.get("repository", {}).get("full_name") == REPOSITORY, "FRESH_RUN_BINDING")
        require(job.get("id") == JOB_ID and job.get("run_id") == RUN_ID
                and job.get("name") == INPUT["job_name"] and job.get("head_sha") == CONTROLLER
                and job.get("status") == "completed" and job.get("conclusion") == INPUT["job_conclusion"], "FRESH_JOB_BINDING")
        steps = job.get("steps")
        require(isinstance(steps, list) and len(steps) <= 64, "FRESH_STEP_LIST")
        for expected in INPUT["expected_steps"]:
            matching = [step for step in steps if step.get("name") == expected["name"]]
            require(len(matching) == 1 and matching[0].get("status") == "completed"
                    and matching[0].get("conclusion") == expected["conclusion"], "FRESH_STEP_BINDING")
        require(artifact.get("id") == ARTIFACT_ID and artifact.get("name") == ARTIFACT_NAME
                and artifact.get("size_in_bytes") == ZIP_BYTES and artifact.get("expired") is False
                and artifact.get("digest") == "sha256:" + ZIP_SHA256
                and artifact.get("created_at") == ARTIFACT_CREATED, "FRESH_ARTIFACT_BINDING")
        if OPAQUE_BACKUP is not None:
            require(artifact.get("expires_at") == OPAQUE_BACKUP["original_expires_at"],
                    "FRESH_OPAQUE_BACKUP_ORIGINAL_EXPIRY")
        workflow_run = artifact.get("workflow_run", {})
        require(workflow_run.get("id") == RUN_ID and workflow_run.get("head_sha") == CONTROLLER
                and workflow_run.get("head_branch") == NATIVE_BRANCH
                and workflow_run.get("repository_id") == REPOSITORY_ID
                and workflow_run.get("head_repository_id") == REPOSITORY_ID, "FRESH_ARTIFACT_RUN")
        self.checkpoint("fresh-metadata-binding.json", {"status": "EXACT_ROOT_BOUND_COMPLETED_RUN_ARTIFACT",
            "metadata_gets": self.metadata_gets, "claim_commit": self.claim,
            "original_zip_gets": 0, "native_acceptance_claimed": False})

    def download_original(self):
        require(self.claim is not None and self.original_zip_gets == 0 and self.delivery_gets == 0, "ONE_ZIP_BOUND")
        self.check_sources()
        self.checkpoint("original-zip-request-1-intent.json", {"endpoint": ZIP_ENDPOINT,
            "claim_commit": self.claim, "request_number": 1, "maximum": 1, "automatic_retry": False})
        self.original_zip_gets = 1
        response = self.open_once(ZIP_ENDPOINT, True)
        try:
            self.checkpoint("original-zip-http.json", {"http_status": response.code, "request_number": 1})
            require(response.code == 302, "ORIGINAL_ZIP_HTTP_STATUS")
            location = response.headers.get("Location")
            require(isinstance(location, str) and len(location) <= 16384, "ONE_REDIRECT_LOCATION")
        finally:
            response.close()
        self.delivery_gets = 1
        response = self.open_once(location, False)
        location = None
        self.raw_path = self.output / f"original-{ARTIFACT_ID}.zip.prefix"
        try:
            self.checkpoint("delivery-http.json", {"http_status": response.code, "delivery_number": 1, "private_url_retained": False})
            require(response.code == 200, "DELIVERY_HTTP_STATUS")
            require(response.headers.get("Content-Encoding", "identity") == "identity", "DELIVERY_ENCODING")
            length = response.headers.get("Content-Length")
            require(length is None or length == str(ZIP_BYTES), "DELIVERY_DECLARED_SIZE")
            started = time.monotonic()
            digest = hashlib.sha256()
            count = 0
            fd = os.open(self.raw_path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
            try:
                with os.fdopen(fd, "wb", closefd=False) as stream:
                    while True:
                        self.remaining()
                        require(time.monotonic() - started <= 90, "DELIVERY_DEADLINE")
                        chunk = response.read(min(CHUNK, ZIP_BYTES - count + 1))
                        if not chunk:
                            break
                        require(count + len(chunk) <= ZIP_BYTES, "DELIVERY_SIZE_LIMIT")
                        stream.write(chunk)
                        stream.flush()
                        os.fsync(fd)
                        digest.update(chunk)
                        count += len(chunk)
            finally:
                os.close(fd)
            require(count == ZIP_BYTES and digest.hexdigest() == ZIP_SHA256, "WHOLE_ZIP_IDENTITY")
        finally:
            response.close()
        raw = read_regular(self.raw_path, ZIP_BYTES)
        require(len(raw) == ZIP_BYTES and hashlib.sha256(raw).hexdigest() == ZIP_SHA256, "ZIP_INDEPENDENT_READBACK")
        self.zip_identity = identity(raw)
        self.checkpoint("original-zip-identity.json", {"status": "EXACT_ORIGINAL_BYTES",
            "artifact_id": ARTIFACT_ID, "raw_prefix_path": str(self.raw_path),
            **self.zip_identity, "original_zip_request_initiations": 1,
            "delivery_request_initiations": 1, "claim_commit": self.claim,
            "native_acceptance_claimed": False})
        self.stage_complete_original_backup(raw)
        return raw

    def stage_complete_original_backup(self, raw):
        """Stage only whole provider-matched bytes for the separately authorized artifact."""
        if OPAQUE_BACKUP is None:
            return
        self.remaining()
        capability = opaque_backup_contract(INPUT)
        require(self.zip_identity == identity(raw) and len(raw) == ZIP_BYTES
                and hashlib.sha256(raw).hexdigest() == ZIP_SHA256,
                "OPAQUE_BACKUP_COMPLETE_ORIGINAL_REQUIRED")
        require(read_regular(self.raw_path, ZIP_BYTES) == raw, "OPAQUE_BACKUP_ORIGINAL_REREAD")
        destination = self.output.parent / OPAQUE_BACKUP_DIRECTORY
        require(not destination.exists() and not destination.is_symlink(), "OPAQUE_BACKUP_NOT_FRESH")
        destination.mkdir(mode=0o700)
        original = write_new(destination, destination / "original.zip", raw, mode=0o600)
        receipt = {
            "schema": "p196.native-original-zip.same-access-backup-staging.v1",
            "status": "COMPLETE_ORIGINAL_IDENTITY_VERIFIED_ARTIFACT_UPLOAD_PENDING",
            "access_classification": capability["access_classification"],
            "capability": capability,
            "request": identity(self.request_raw),
            "source_manifest": identity(self.manifest_raw),
            "source": self.control_identities[SOURCE],
            "original_zip": {**identity(raw), "filename": "original.zip", "mode": "0600"},
            "original_run_id": RUN_ID, "original_attempt": ATTEMPT,
            "original_artifact_id": ARTIFACT_ID,
            "original_zip_request_initiations": self.original_zip_gets,
            "delivery_request_initiations": self.delivery_gets,
            "member_validation_status": "UNVALIDATED_ORIGINAL_ARCHIVE",
            "semantic_acceptance": False, "native_acceptance_claimed": False,
            "privacy_scan_completed_by_this_copy": False,
            "git_export_authorized": False,
            "raw_prefix_exported": False,
            "original_private_delivery_url_added": False,
            "actual_artifact_upload": None,
        }
        saved = write_json(destination, destination / "custody.json", receipt)
        self.opaque_original_backup = {
            "status": receipt["status"], "access_classification": capability["access_classification"],
            "destination_artifact": capability["destination_artifact"],
            "original_zip": identity(raw), "staging_receipt": identity(encode(receipt)),
            "retention_days": capability["retention_days"],
            "original_expires_at": capability["original_expires_at"],
            "member_validation_status": "UNVALIDATED_ORIGINAL_ARCHIVE",
            "actual_artifact_upload": None,
        }
        self.remaining()

    def retain_zip_parts(self, raw):
        """Derived bounded ASCII copies of the same fully validated whole original ZIP."""
        require(0 < len(raw) <= MAX_ARCHIVE, "ZIP_PARTS_RAW_BOUND")
        require(self.completed_zip_privacy_check
                and identity(raw) == self.zip_identity
                and len(raw) == ZIP_BYTES and hashlib.sha256(raw).hexdigest() == ZIP_SHA256,
                "ZIP_PARTS_COMPLETE_VALIDATED_ORIGINAL")
        original = self.retained / "request-1" / f"original-{ARTIFACT_ID}.zip"
        require(read_regular(original, MAX_ARCHIVE) == raw, "ZIP_PARTS_WHOLE_REREAD")
        pieces = []
        joined = bytearray()
        offset = 0
        for index, start in enumerate(range(0, len(raw), ZIP_PART_BYTES)):
            self.remaining()
            require(index < 8 and start == offset, "ZIP_PARTS_COUNT_OR_OFFSET")
            part = raw[start:start + ZIP_PART_BYTES]
            encoded = base64.b64encode(part) + b"\n"
            destination = self.retained / "request-1" / "zip-parts" / ("%03d.b64" % index)
            saved = write_new(self.retained, destination, encoded)
            reread = read_regular(destination, 2 * ZIP_PART_BYTES)
            require(reread == encoded and reread.endswith(b"\n")
                    and reread.count(b"\n") == 1, "ZIP_PARTS_ENCODING_READBACK")
            decoded = base64.b64decode(reread[:-1], validate=True)
            require(decoded == part and base64.b64encode(decoded) + b"\n" == reread,
                    "ZIP_PARTS_DECODE_READBACK")
            pieces.append({
                "index": index, "offset_bytes": offset,
                "decoded": identity(decoded),
                "encoded": {"path": str(destination.relative_to(self.workspace)),
                            **identity(reread)},
            })
            joined.extend(decoded)
            offset += len(decoded)
        require(offset == len(raw) and bytes(joined) == raw
                and identity(bytes(joined)) == self.zip_identity, "ZIP_PARTS_WHOLE_CONCATENATION")
        manifest = {
            "schema": "p196.frontier-native-git.original-zip-parts.v1",
            "status": "COMPLETE_DERIVED_PARTS_OF_VALIDATED_ORIGINAL",
            "artifact_id": ARTIFACT_ID, "whole_original": self.zip_identity,
            "whole_original_path": str(original.relative_to(self.workspace)),
            "encoding": "canonical-base64-with-one-final-LF",
            "decoded_part_bytes_max": ZIP_PART_BYTES, "parts": pieces,
            "part_count": len(pieces), "total_decoded_bytes": offset,
            "concatenated_identity": identity(bytes(joined)),
            "original_zip_requests": self.original_zip_gets,
            "additional_original_requests": 0, "native_acceptance_claimed": False,
        }
        destination = self.retained / "request-1" / "zip-parts" / "manifest.json"
        saved = write_json(self.retained, destination, manifest)
        return {
            "manifest": {"path": str(destination.relative_to(self.workspace)),
                         **identity(read_regular(destination, MAX_JSON))},
            "whole_original": self.zip_identity, "part_count": len(pieces),
            "decoded_part_bytes_max": ZIP_PART_BYTES,
        }

    def scan_and_retain(self, raw):
        if ACTIVE_MAX_EXPANDED == FULL_EXPANDED or INPUT["evidence_kind"] == FRONTIER_KIND:
            require(OPAQUE_BACKUP is not None and self.opaque_original_backup is not None,
                    "FULL_CAPACITY_OPAQUE_NOT_STAGED")
            preserved = self.opaque_original_backup
            directory = self.output.parent / OPAQUE_BACKUP_DIRECTORY
            require(preserved.get("original_zip") == self.zip_identity == identity(raw)
                    and preserved.get("actual_artifact_upload") is None,
                    "FULL_CAPACITY_OPAQUE_IDENTITY")
            require(read_regular(directory / "original.zip", MAX_ARCHIVE) == raw,
                    "FULL_CAPACITY_OPAQUE_REREAD")
            receipt_raw = read_regular(directory / "custody.json", MAX_JSON)
            require(identity(receipt_raw) == preserved.get("staging_receipt")
                    and json.loads(receipt_raw).get("capability") == OPAQUE_BACKUP,
                    "FULL_CAPACITY_OPAQUE_RECEIPT")
        with zipfile.ZipFile(io.BytesIO(raw), "r") as archive:
            infos = archive.infolist()
            require(len(infos) <= MAX_ENTRIES, "ZIP_ENTRY_LIMIT")
            names, regular_names = set(), set()
            declared = 0
            directory_rows = []
            for info in infos:
                self.remaining()
                name = info.orig_filename
                require(name == info.filename and "\0" not in name and "\\" not in name
                        and not name.startswith("/") and not re.match("^[A-Za-z]:", name)
                        and not any(ord(c) < 32 or ord(c) == 127 for c in name), "ZIP_MEMBER_NAME")
                canonical = name[:-1] if name.endswith("/") else name
                pieces = canonical.split("/")
                require(canonical and all(x not in ("", ".", "..") for x in pieces)
                        and len(pieces) <= 24 and len(name.encode("utf-8")) <= 4096
                        and canonical not in names, "ZIP_MEMBER_PATH_OR_DUPLICATE")
                names.add(canonical)
                mode = (info.external_attr >> 16) & 0xffff
                kind = stat.S_IFMT(mode)
                require(not info.flag_bits & 1 and info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED), "ZIP_ENCRYPTION_OR_METHOD")
                require(kind in (0, stat.S_IFREG, stat.S_IFDIR), "ZIP_SYMLINK_OR_SPECIAL")
                require(info.is_dir() == (kind == stat.S_IFDIR) if kind else True, "ZIP_DIRECTORY_TYPE")
                require(info.file_size <= MAX_MEMBER and info.compress_size <= ZIP_BYTES, "ZIP_MEMBER_BOUND")
                if info.is_dir():
                    require(info.file_size == 0 and info.CRC == 0, "ZIP_DIRECTORY_CONTENT")
                else:
                    regular_names.add(canonical)
                declared += info.file_size
                require(declared <= ACTIVE_MAX_EXPANDED, "ZIP_EXPANDED_LIMIT")
                directory_rows.append({"path": name, "canonical_path": canonical, "directory": info.is_dir(),
                    "declared_bytes": info.file_size, "compressed_bytes": info.compress_size,
                    "crc32": "%08x" % info.CRC, "external_attr": info.external_attr,
                    "zip_mode": format(mode, "06o"), "create_system": info.create_system,
                    "date_time": list(info.date_time), "compression": info.compress_type,
                    "header_offset": info.header_offset, "flags": info.flag_bits,
                    "extra_base64": base64.b64encode(info.extra).decode("ascii"),
                    "comment_base64": base64.b64encode(info.comment).decode("ascii")})
            require(0 < len(regular_names) <= MAX_ENTRIES, "ZIP_OBSERVED_REGULAR_MEMBER_BOUND")
            require(ACTIVE_REGULAR_MEMBERS is None
                    or len(regular_names) <= ACTIVE_REGULAR_MEMBERS, "ZIP_REGULAR_MEMBER_PROFILE_BOUND")
            for path in names:
                pieces = path.split("/")
                require(not any("/".join(pieces[:i]) in regular_names for i in range(1, len(pieces))), "ZIP_FILE_PARENT_COLLISION")
            write_json(self.retained, self.retained / "request-1" / "central-inventory.json",
                {"schema": "p196.native-original-zip-custody.central-inventory.v1",
                 "status": "CENTRAL_METADATA_ONLY_BEFORE_MEMBER_READ", "raw_zip": self.zip_identity,
                 "entries": directory_rows, "declared_expanded_bytes": declared,
                 "archive_comment_base64": base64.b64encode(archive.comment).decode("ascii")})
            for index, (info, row) in enumerate(zip(infos, directory_rows)):
                self.remaining()
                if info.is_dir():
                    self.member_rows.append({**row, "member_read_status": "EMPTY_DIRECTORY_METADATA"})
                    continue
                data = bytearray()
                crc = 0
                with archive.open(info, "r") as stream:
                    while True:
                        self.remaining()
                        chunk = stream.read(min(CHUNK, info.file_size - len(data) + 1))
                        if not chunk:
                            break
                        require(len(data) + len(chunk) <= info.file_size, "MEMBER_ACTUAL_LIMIT")
                        data.extend(chunk)
                        crc = zlib.crc32(chunk, crc)
                member = bytes(data)
                require(len(member) == info.file_size and crc & 0xffffffff == info.CRC, "MEMBER_SIZE_OR_CRC")
                no_secrets(member, self.token)
                try:
                    member.decode("utf-8")
                    text_encoding = "utf-8"
                except UnicodeDecodeError:
                    text_encoding = None
                destination = self.retained / "request-1" / "members" / ("%03d.body" % index)
                saved = write_new(self.retained, destination, member)
                self.member_rows.append({**row, "member_read_status": "COMPLETE_SIZE_CRC_HASH_READBACK",
                    "complete_body": saved, "text_encoding": text_encoding,
                    "original_member_metadata_preserved": True, "new_storage_mode": "0644"})
            require(len(self.member_rows) == len(infos)
                    and {r["canonical_path"] for r in self.member_rows} == names
                    and {r["canonical_path"] for r in self.member_rows if not r["directory"]} == regular_names,
                    "COMPLETE_OBSERVED_MEMBER_CENSUS")
        no_secrets(raw, self.token)
        self.completed_zip_privacy_check = True
        write_new(self.retained, self.retained / "request-1" / f"original-{ARTIFACT_ID}.zip", raw)
        if INPUT["evidence_kind"] == FRONTIER_KIND:
            self.zip_parts = self.retain_zip_parts(raw)
        write_json(self.retained, self.retained / "request-1" / "member-inventory.json",
            {"schema": "p196.native-original-zip-custody.member-inventory.v1",
             "status": "COMPLETE_ORIGINAL_ZIP_AND_ALL_OBSERVED_MEMBERS_DATA_ONLY",
             "raw_zip": self.zip_identity, "members": self.member_rows,
             "regular_members": len(regular_names), "actual_expanded_bytes": sum(r["declared_bytes"] for r in self.member_rows),
             "original_modes_metadata_only": True, "native_acceptance_claimed": False})
        self.capture_passed = True

    def finish(self):
        prefix = self.output / f"original-{ARTIFACT_ID}.zip.prefix"
        private_prefix = None
        if prefix.exists():
            data = read_regular(prefix, ZIP_BYTES)
            private_prefix = {"path": str(prefix), **identity(data),
                "mode": format(stat.S_IMODE(prefix.lstat().st_mode), "04o"),
                "status": "PRIVATE_LOCAL_PREFIX_NEVER_EXPORTED_BY_FINISH"}
        result = {"schema": "p196.native-original-zip-custody.capture-result.v1",
            "status": "ORIGINAL_EVIDENCE_CAPTURED_NOT_INDEPENDENTLY_ACCEPTED"
                      if self.capture_passed and self.error is None else "FAILED_CUSTODY_ATTEMPT",
            "error_code": self.error, "claim_commit": self.claim,
            "original_zip_request_initiations": self.original_zip_gets,
            "delivery_request_initiations": self.delivery_gets, "metadata_gets": self.metadata_gets,
            "maximum_original_zip_request_initiations": 1, "automatic_retry": False,
            "original_zip_identity": self.zip_identity, "members_completed": self.member_rows,
            "request": identity(self.request_raw), "source_manifest": identity(self.manifest_raw),
            "original_run": {"id": RUN_ID, "attempt": ATTEMPT, "job": JOB_ID,
                "controller": CONTROLLER, "expected_provider_conclusion": INPUT["run_conclusion"],
                "source_candidate": SOURCE_CANDIDATE, "source_tree": INPUT["source_tree"],
                "evidence_kind": INPUT["evidence_kind"], "input": identity(encode(INPUT))},
            "current_executor": CURRENT_EXECUTOR, "current_fence": CURRENT_FENCE,
            "historical234_identity_reused": False, "native_acceptance_claimed": False,
            "mathematical_tools_invoked": 0, "job_log_endpoints_called": 0,
            "claim_and_data_branch_only": BRANCH, "elapsed_seconds": time.monotonic() - self.started,
            "git_publication_status": "PENDING_SEPARATE_REAL_OS_RESULT",
            "privacy_passed": self.privacy_passed,
            "complete_bounded_ZIP_privacy_check": self.completed_zip_privacy_check,
            "private_original_prefix": private_prefix,
            "opaque_original_artifact_backup": self.opaque_original_backup}
        if INPUT["evidence_kind"] == FRONTIER_KIND:
            result["derived_zip_parts"] = getattr(self, "zip_parts", None)
        self.checkpoint("capture-result.json", result)
        if self.claim is not None and self.privacy_passed:
            self.check_sources()
            write_json(self.retained, self.retained / "request-1" / "capture-result.json", result)
            write_new(self.retained, self.retained / "request-1" / "request.json", self.request_raw)
            write_new(self.retained, self.retained / "request-1" / "source-manifest.json", self.manifest_raw)
            write_json(self.retained, self.retained / "request-1" / "prepublication-command-ledger.json",
                       {"commands": self.command_records, "later_publication_commands_in_backup": True})
            count = 0
            with os.scandir(self.output / "commands") as commands:
                for entry in commands:
                    count += 1
                    require(count <= 128 and re.fullmatch(r"[0-9]{3}\.(stdout|stderr)", entry.name)
                            and entry.is_file(follow_symlinks=False), "COMMAND_CUSTODY_SCOPE")
                    data = read_regular(self.output / "commands" / entry.name, MAX_COMMAND)
                    no_secrets(data, self.token)
                    write_new(self.retained, self.retained / "request-1" / "commands" / entry.name, data)
            self.final_commit = self.publish_commit(self.claim,
                "Retain complete original evidence ZIP and members; no acceptance claim", final=True)
        self.checkpoint("git-delivery.json", {"claim_commit": self.claim,
            "final_commit": self.final_commit, "git_push_attempts": self.git_push_attempts,
            "native_acceptance_claimed": False,
            "status": "REMOTE_EXACT_COMMIT_READBACK" if self.final_commit else "NO_DATA_COMMIT"})
        self.checkpoint("complete-command-ledger.json", {"commands": self.command_records})
        print("final_custody_commit=" + (self.final_commit or "NONE"), flush=True)
        if INPUT["evidence_kind"] == FRONTIER_KIND:
            small = frontier_terminal_summary(result, self.final_commit)
            print("P196_FRONTIER_ZIP_SUMMARY_V1 " + small.decode("utf-8").rstrip("\n"), flush=True)
        summary = os.environ.get("GITHUB_STEP_SUMMARY")
        if summary:
            with open(summary, "a", encoding="utf-8") as stream:
                stream.write("## Original artifact evidence custody\n\n")
                stream.write("Claim commit: " + (self.claim or "NONE") + "\n\n")
                stream.write("Final custody commit: " + (self.final_commit or "NONE") + "\n\n")
                stream.write("Native acceptance: false. Original ZIP request initiations: " + str(self.original_zip_gets) + ".\n")
        return 0 if self.capture_passed and self.error is None and self.final_commit else 1

def frontier_terminal_summary(result, final_commit):
    """Bounded delivery locator only; all complete original records remain in Git DATA."""
    require(final_commit is None or isinstance(final_commit, str)
            and re.fullmatch("[0-9a-f]{40}", final_commit), "SUMMARY_COMMIT")
    value = {
        "schema": "p196.frontier-native-git.original-zip-terminal-summary.v1",
        "capture_status": result["status"], "error_code": result["error_code"],
        "claim_commit": result["claim_commit"], "data_commit": final_commit,
        "artifact_id": ARTIFACT_ID, "original_zip": result["original_zip_identity"],
        "derived_zip_parts": result.get("derived_zip_parts"),
        "original_run": result["original_run"],
        "original_zip_requests": result["original_zip_request_initiations"],
        "delivery_requests": result["delivery_request_initiations"],
        "member_count": len(result["members_completed"]),
        "expanded_bytes": sum(row["declared_bytes"] for row in result["members_completed"]),
        "capture_result": identity(encode(result)),
        "collector_run_id": os.environ.get("GITHUB_RUN_ID"),
        "collector_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "collector_controller": os.environ.get("GITHUB_SHA"),
        "native_acceptance_claimed": False, "independent_actual_acceptance": None,
        "later_provider_and_upload": None,
    }
    raw = (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")
    require(len(raw) <= 8192, "TERMINAL_SUMMARY_BOUND")
    return raw

def safe_error(error):
    if isinstance(error, Stop) and re.fullmatch("[A-Z0-9_]+", str(error)):
        return str(error)
    return type(error).__name__

def signal_stop(number, frame):
    raise Stop("SIGNAL_" + str(number))

def describe_opaque_backup():
    """Recheck the exact separate two-file staging area; emit no original bytes."""
    workspace = Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True)
    runner = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    request_raw = read_regular(workspace / REQUEST, MAX_JSON)
    request = json.loads(request_raw)
    bind_input(request)
    destination = runner / OPAQUE_BACKUP_DIRECTORY
    if OPAQUE_BACKUP is None or (not destination.exists() and not destination.is_symlink()):
        require(not destination.exists() and not destination.is_symlink(), "OPAQUE_BACKUP_DISABLED_BUT_PRESENT")
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="ascii") as output:
            output.write("ready=false\n")
        print("opaque_original_backup=NOT_STAGED_OR_DISABLED", flush=True)
        return 0
    require(stat.S_ISDIR(destination.lstat().st_mode) and not destination.is_symlink()
            and destination.lstat().st_uid == os.getuid(), "OPAQUE_BACKUP_DIRECTORY_TYPE")
    names = set()
    with os.scandir(destination) as entries:
        for entry in entries:
            require(len(names) < 2 and entry.name not in names
                    and entry.name in {"original.zip", "custody.json"}
                    and entry.is_file(follow_symlinks=False), "OPAQUE_BACKUP_ENTRY_BOUND")
            names.add(entry.name)
    require(names == {"original.zip", "custody.json"}, "OPAQUE_BACKUP_EXACT_TWO_FILES")
    for filename, mode in (("original.zip", 0o600), ("custody.json", 0o644)):
        observed = (destination / filename).lstat()
        require(stat.S_ISREG(observed.st_mode) and stat.S_IMODE(observed.st_mode) == mode
                and observed.st_uid == os.getuid() and observed.st_nlink == 1,
                "OPAQUE_BACKUP_FILE_MODE_OWNER")
    receipt_raw = read_regular(destination / "custody.json", MAX_JSON)
    receipt = json.loads(receipt_raw)
    raw = read_regular(destination / "original.zip", MAX_ARCHIVE)
    require(len(raw) == ZIP_BYTES and hashlib.sha256(raw).hexdigest() == ZIP_SHA256
            and receipt.get("original_zip") == {**identity(raw), "filename": "original.zip", "mode": "0600"},
            "OPAQUE_BACKUP_WHOLE_IDENTITY")
    require(receipt.get("schema") == "p196.native-original-zip.same-access-backup-staging.v1"
            and receipt.get("status") == "COMPLETE_ORIGINAL_IDENTITY_VERIFIED_ARTIFACT_UPLOAD_PENDING"
            and receipt.get("capability") == OPAQUE_BACKUP
            and receipt.get("request") == identity(request_raw)
            and receipt.get("source_manifest") == identity(read_regular(workspace / MANIFEST, MAX_JSON))
            and receipt.get("source") == identity(read_regular(workspace / SOURCE, MAX_JSON))
            and receipt.get("original_run_id") == RUN_ID and receipt.get("original_attempt") == ATTEMPT
            and receipt.get("original_artifact_id") == ARTIFACT_ID
            and receipt.get("original_zip_request_initiations") == 1
            and receipt.get("delivery_request_initiations") == 1
            and receipt.get("member_validation_status") == "UNVALIDATED_ORIGINAL_ARCHIVE"
            and receipt.get("semantic_acceptance") is False
            and receipt.get("native_acceptance_claimed") is False
            and receipt.get("git_export_authorized") is False
            and receipt.get("raw_prefix_exported") is False
            and receipt.get("actual_artifact_upload") is None, "OPAQUE_BACKUP_RECEIPT_BINDING")
    # Re-evaluate expiry immediately before the bounded upload step.
    capability = opaque_backup_contract(INPUT)
    require(read_regular(destination / "original.zip", MAX_ARCHIVE) == raw
            and read_regular(destination / "custody.json", MAX_JSON) == receipt_raw,
            "OPAQUE_BACKUP_FINAL_REREAD")
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="ascii") as output:
        output.write("ready=true\nartifact_name=" + capability["destination_artifact"]
                     + "\nretention_days=" + str(capability["retention_days"]) + "\n")
    print("opaque_original_backup=" + json.dumps({
        "status": "COMPLETE_ORIGINAL_IDENTITY_VERIFIED_ARTIFACT_UPLOAD_PENDING",
        "destination_artifact": capability["destination_artifact"],
        "original_zip": identity(raw), "custody_receipt": identity(receipt_raw),
        "member_validation_status": "UNVALIDATED_ORIGINAL_ARCHIVE",
        "actual_artifact_upload": None}, sort_keys=True), flush=True)
    return 0

def backup_only():
    """Local bounded copies only. No HTTP, Git, mathematical tool or original acquisition."""
    runner = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    workspace = Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True)
    bind_input(json.loads(read_regular(workspace / REQUEST, MAX_JSON)))
    destination = runner / "p196-native-custody-backup"
    require(not destination.exists() and not destination.is_symlink(), "BACKUP_NOT_FRESH")
    destination.mkdir(mode=0o700)
    roots = [("collector", runner / "p196-original-evidence-custody"),
             ("streams", runner / "p196-native-custody-streams"),
             ("retained", workspace / "retained")]
    token = os.environ.get("GITHUB_TOKEN", "")
    started = time.monotonic()
    pending, observations, directory_states, withheld_originals, total, count = [], [], [], [], 0, 0
    try:
        for label, root in roots:
            if not root.exists() and not root.is_symlink():
                observations.append({"root": str(root), "status": "ABSENT"})
                continue
            root_stat = root.lstat()
            require(stat.S_ISDIR(root_stat.st_mode) and not root.is_symlink(), "BACKUP_ROOT_TYPE")
            stack = [(root, ())]
            while stack:
                require(time.monotonic() - started < 120, "BACKUP_DEADLINE")
                directory, components = stack.pop()
                require(len(components) <= 28, "BACKUP_DEPTH")
                before = stable(directory.lstat())
                with os.scandir(directory) as entries:
                    for entry in entries:
                        count += 1
                        require(count <= 512, "BACKUP_ENTRY_BOUND")
                        require(entry.name not in (".", "..") and "/" not in entry.name, "BACKUP_NAME")
                        path = directory / entry.name
                        st = entry.stat(follow_symlinks=False)
                        require(not entry.is_symlink(), "BACKUP_SYMLINK")
                        relative = components + (entry.name,)
                        if stat.S_ISDIR(st.st_mode):
                            stack.append((path, relative))
                        else:
                            require(stat.S_ISREG(st.st_mode) and st.st_size <= MAX_MEMBER, "BACKUP_FILE_TYPE_SIZE")
                            total += st.st_size
                            require(total <= ACTIVE_BACKUP_BYTES, "BACKUP_AGGREGATE")
                            data = read_regular(path, MAX_MEMBER)
                            raw_zip_name = path.name in (f"original-{ARTIFACT_ID}.zip", f"original-{ARTIFACT_ID}.zip.prefix", "failed-original-prefix.bin")
                            if raw_zip_name and not (len(data) == ZIP_BYTES and hashlib.sha256(data).hexdigest() == ZIP_SHA256):
                                withheld_originals.append({"path": str(path), **identity(data),
                                    "mode": format(stat.S_IMODE(st.st_mode), "04o"),
                                    "status": "PRIVATE_UNVALIDATED_ZIP_BYTES_NOT_EXPORTED"})
                                continue
                            no_secrets(data, token)
                            if raw_zip_name:
                                with zipfile.ZipFile(io.BytesIO(data), "r") as archive:
                                    infos = archive.infolist()
                                    require(len(infos) <= MAX_ENTRIES and sum(i.file_size for i in infos) <= ACTIVE_MAX_EXPANDED, "BACKUP_ZIP_BOUND")
                                    require(ACTIVE_REGULAR_MEMBERS is None
                                            or sum(not info.is_dir() for info in infos) <= ACTIVE_REGULAR_MEMBERS,
                                            "BACKUP_ZIP_REGULAR_MEMBER_BOUND")
                                    for info in infos:
                                        require(info.file_size <= MAX_MEMBER and not info.flag_bits & 1, "BACKUP_ZIP_MEMBER")
                                        with archive.open(info, "r") as member_stream:
                                            member = member_stream.read(info.file_size + 1)
                                        require(len(member) == info.file_size, "BACKUP_ZIP_EXTENT")
                                        no_secrets(member, token)
                            pending.append((path, destination.joinpath(label, *relative), identity(data), stable(st)))
                require(stable(directory.lstat()) == before, "BACKUP_DIRECTORY_CHANGED")
                directory_states.append((directory, before))
                observations.append({"path": str(directory), "status": "BOUNDED_DIRECTORY_READ"})
        # All privacy/extent checks finish before copying into the upload directory.
        for path, target, ident, original_stat in pending:
            require(time.monotonic() - started < 150, "BACKUP_COPY_DEADLINE")
            data = read_regular(path, MAX_MEMBER)
            require(identity(data) == ident and stable(path.lstat()) == original_stat, "BACKUP_PREIMAGE_CHANGED")
            write_new(destination, target, data)
        for directory, observed in directory_states:
            require(stable(directory.lstat()) == observed, "BACKUP_FINAL_DIRECTORY_CHANGED")
        write_json(destination, destination / "backup-status.json", {
            "status": "COMPLETE_SAFE_EXPORT_WITH_PRIVATE_ORIGINALS_WITHHELD" if withheld_originals else "COMPLETE_BOUNDED_LOCAL_ORIGINALS_AND_STATUS_COPY",
            "private_originals_not_exported": withheld_originals,
            "files": [{"original_path": str(p), "backup_path": str(t), **i} for p, t, i, st in pending],
            "observations": observations, "file_count": len(pending), "bytes": total,
            "native_acceptance_claimed": False, "http_calls": 0, "git_calls": 0})
        return 0
    except BaseException as error:
        write_json(destination, destination / "backup-failure.json", {
            "status": "BACKUP_INCOMPLETE_NO_NEW_SOURCE_OR_RUNTIME_ACCEPTANCE",
            "error_code": safe_error(error), "observations": observations,
            "private_originals_not_exported": withheld_originals,
            "observed_files": len(pending), "observed_bytes": total, "native_acceptance_claimed": False})
        return 1

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--request")
    parser.add_argument("--manifest")
    parser.add_argument("--output")
    parser.add_argument("--backup-only", action="store_true")
    parser.add_argument("--describe-opaque-backup", action="store_true")
    args = parser.parse_args()
    if args.describe_opaque_backup:
        require(not args.backup_only and args.request is None and args.manifest is None and args.output is None,
                "OPAQUE_BACKUP_ARGUMENTS")
        return describe_opaque_backup()
    if args.backup_only:
        require(args.request is None and args.manifest is None and args.output is None, "BACKUP_ARGUMENTS")
        return backup_only()
    require(all((args.request, args.manifest, args.output)), "COLLECT_ARGUMENTS")
    signal.signal(signal.SIGTERM, signal_stop)
    signal.signal(signal.SIGINT, signal_stop)
    signal.signal(signal.SIGALRM, signal_stop)
    signal.setitimer(signal.ITIMER_REAL, TOTAL_SECONDS)
    collector = None
    exit_code = 1
    try:
        collector = Collector(Path(args.request).absolute(), Path(args.manifest).absolute(), Path(args.output).absolute())
        collector.validate_inputs()
        collector.durable_claim()
        collector.fresh_metadata()
        raw = collector.download_original()
        collector.scan_and_retain(raw)
        collector.check_sources()
    except BaseException as error:
        code = safe_error(error)
        print("collector_error_code=" + code, flush=True)
        if collector is not None:
            collector.error = code
            if code.startswith("PRIVATE_"):
                collector.privacy_passed = False
    finally:
        if collector is not None:
            try:
                exit_code = collector.finish()
            except BaseException as error:
                code = safe_error(error)
                print("retention_error_code=" + code, flush=True)
                try:
                    collector.checkpoint("retention-failure.json", {"status": "RETENTION_INCOMPLETE",
                        "error_code": code, "claim_commit": collector.claim, "final_commit": collector.final_commit,
                        "original_zip_request_initiations": collector.original_zip_gets,
                        "native_acceptance_claimed": False})
                except BaseException:
                    pass
                exit_code = 1
        signal.setitimer(signal.ITIMER_REAL, 0)
    return exit_code

if __name__ == "__main__":
    sys.exit(main())
