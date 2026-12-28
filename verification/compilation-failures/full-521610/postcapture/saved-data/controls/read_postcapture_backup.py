#!/usr/bin/env python3
"""DATA-only exact collector-backup reader. Selected receipts, no target execution."""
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
PARENT = "7ec5a3ab6d129420ffa8721c1b7da6805f83df18"
CURRENT_EXECUTOR, CURRENT_FENCE = "301", 20
BRANCH = RUN_ID = ATTEMPT = JOB_ID = CONTROLLER = SOURCE_CANDIDATE = None
NATIVE_BRANCH = ARTIFACT_ID = ARTIFACT_NAME = ZIP_BYTES = ZIP_SHA256 = ARTIFACT_CREATED = None
INPUT = None
OPAQUE_BACKUP = None
OPAQUE_BACKUP_DIRECTORY = "p196-opaque-original-artifact-backup"
OPAQUE_BACKUP_EXPIRY_MARGIN = 86400 + 20 * 60
WORK_SECONDS, TOTAL_SECONDS = 480, 660
MAX_EXPANDED, MAX_MEMBER, MAX_ENTRIES = 64 * 1024**2, 16 * 1024**2, 1024
MAX_ARCHIVE = 38077216  # Exact separately authorized backup artifact, not the producer ZIP.
EXPECTED_REGULAR = None  # Observed at intake; no predecessor member count is reused.
MAX_JSON, MAX_COMMAND, CHUNK = 2 * 1024**2, 1024**2, 64 * 1024
MIN_FREE = 256 * 1024**2
WORKFLOW = ".github/workflows/postcapture-backup-receipts.yml"
SOURCE = "controls/read_postcapture_backup.py"
REQUEST = "controls/request.json"
MANIFEST = "controls/source-manifest.json"
REVIEW = "controls/independent-source-review.json"
TEST = "controls/test_postcapture_backup.py"
CONTROL_PATHS = {WORKFLOW, SOURCE, REQUEST, MANIFEST, REVIEW, TEST}
API_ROOT = "https://api.github.com/repos/" + REPOSITORY
ZIP_ENDPOINT = None
METADATA_ENDPOINTS = ()
SECRET_PATTERN = re.compile(rb"(?:\bgh[pousr]_[A-Za-z0-9]{20,}|\bgithub_pat_[A-Za-z0-9_]{20,}|[?&](?:sig|X-Amz-Signature)=[^&\s\"'<>]+)", re.I)
ALLOWED_DOWNLOAD_SUFFIXES = (".blob.core.windows.net", ".actions.githubusercontent.com")
ALLOWED_REVIEWERS = ("/root",)

# Fixed distinct collector backup; the producer ZIP is never requested.
BACKUP_RUN, BACKUP_ATTEMPT, BACKUP_JOB = 52185756027, 1, 161373533181
BACKUP_CONTROLLER = "dd0d9f1a3e6e2ad6c66c9e19494e131b49e4b44b"
BACKUP_CONTROLLER_TREE = "ed4c8be2b6c365146555be8fc719ebb1826ddc2b"
BACKUP_ARTIFACT = 18005963601
BACKUP_ARTIFACT_NAME = "original-evidence-custody-52185756027-1"
BACKUP_ARCHIVE_BYTES = 38077216
BACKUP_ARCHIVE_SHA256 = "094e918ea8a75f2b345bb9f6b64daf670c5723021e60deca75f87ee6384217a7"
ORIGINAL_CLAIM = "5c2f18e07a04fba163e430a2263a5e604df22df3"
ORIGINAL_DATA = "7ec5a3ab6d129420ffa8721c1b7da6805f83df18"
ORIGINAL_BRANCH = "maintenance/subject-migration-evidence-custody-52161068173-18005775909-full-originals-control1"
PRODUCER_TEMP = "/home/runner/work/_temp"
PRODUCER_WORKSPACE = "/home/runner/work/p196-algorithm/p196-algorithm"
PRODUCER_OUTPUT = PRODUCER_TEMP + "/p196-original-evidence-custody"
PRODUCER_BACKUP = PRODUCER_TEMP + "/p196-native-custody-backup"
BACKUP_PREFIX, STREAM_PREFIX = "p196-native-custody-backup/", "p196-native-custody-streams/"
COLLECTOR_PREFIX = BACKUP_PREFIX + "collector/"
MAX_SELECTED_MEMBER, MAX_SELECTED_TOTAL = 1024**2, 8 * 1024**2
MAX_SELECTED_FILES, MAX_CENTRAL_BYTES = 256, 2 * 1024**2
FIXED_COLLECTOR_RECEIPTS = (
    "git-delivery.json", "complete-command-ledger.json", "data-tree-readback.json",
    "claim-tree-readback.json", "capture-result.json", "validated-inputs.json",
    "durable-claim.json", "original-zip-identity.json", "fresh-metadata-binding.json",
    "original-zip-http.json", "delivery-http.json", "original-zip-request-1-intent.json",
    "metadata-http-00.json", "metadata-http-01.json", "metadata-http-02.json",
)
FIXED_STREAMS = ("outer-exit.txt", "backup-exit.txt", "collector.stdout",
                 "collector.stderr", "backup.stdout", "backup.stderr")
REQUIRED_RECEIPTS = frozenset(
    [COLLECTOR_PREFIX + x for x in FIXED_COLLECTOR_RECEIPTS]
    + [STREAM_PREFIX + x for x in FIXED_STREAMS]
    + [BACKUP_PREFIX + "backup-status.json"])
COMMAND_MEMBER = re.compile(re.escape(COLLECTOR_PREFIX) + r"commands/[0-9]{3}\.(stdout|stderr)\Z")
ORIGINAL_CAPTURE_PIN = {"bytes": 62677,
    "sha256": "577ffc197d3cf67456f16872d739583ea456e382dacfcd43a5f3aac359debb98",
    "git_blob": "259b8858c67071092ff4eede4d696f898a32447b"}
ORIGINAL_INVENTORY_PIN = {"bytes": 59880,
    "sha256": "a5f45a3edeb26cc349d0b16fa16f3c528f5ebba95110cd46d471f75ec8f845e4",
    "git_blob": "41946d566788c1f7bd011b8c451d00b486b68c9a"}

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

def bind_input(request):
    """Validate bounded DATA before deriving endpoints; independent review binds its exact bytes."""
    global INPUT, OPAQUE_BACKUP, BRANCH, RUN_ID, ATTEMPT, JOB_ID, CONTROLLER, SOURCE_CANDIDATE
    global NATIVE_BRANCH, ARTIFACT_ID, ARTIFACT_NAME, ZIP_BYTES, ZIP_SHA256, ARTIFACT_CREATED
    global ZIP_ENDPOINT, METADATA_ENDPOINTS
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
    require(value["evidence_kind"] == "collector-backup-postcapture", "INPUT_KIND")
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
    require(OPAQUE_BACKUP is not None, "EXACT_COMPLETE_BACKUP_RETENTION_AUTHORIZATION_REQUIRED")
    require(value["run_id"] == BACKUP_RUN and value["attempt"] == BACKUP_ATTEMPT
            and value["job_id"] == BACKUP_JOB and value["job_name"] == "collect"
            and value["controller"] == BACKUP_CONTROLLER
            and value["source_candidate"] == BACKUP_CONTROLLER
            and value["source_tree"] == BACKUP_CONTROLLER_TREE
            and value["head_branch"] == ORIGINAL_BRANCH
            and value["run_conclusion"] == "success" and value["job_conclusion"] == "success"
            and artifact["id"] == BACKUP_ARTIFACT and artifact["name"] == BACKUP_ARTIFACT_NAME
            and artifact["bytes"] == BACKUP_ARCHIVE_BYTES
            and artifact["sha256"] == BACKUP_ARCHIVE_SHA256, "FIXED_BACKUP_SUBJECT")
    supplied = {d["role"]: {k: d[k] for k in ("bytes", "sha256", "git_blob")}
                for d in evidence}
    require(len(supplied) == len(evidence)
            and supplied.get("original-capture") == ORIGINAL_CAPTURE_PIN
            and supplied.get("original-member-inventory") == ORIGINAL_INVENTORY_PIN,
            "FIXED_ORIGINAL_CUSTODY_SUBJECTS")
    INPUT = value
    RUN_ID, ATTEMPT, JOB_ID = value["run_id"], value["attempt"], value["job_id"]
    CONTROLLER, SOURCE_CANDIDATE = value["controller"], value["source_candidate"]
    NATIVE_BRANCH = value["head_branch"]
    ARTIFACT_ID, ARTIFACT_NAME = artifact["id"], artifact["name"]
    ZIP_BYTES, ZIP_SHA256, ARTIFACT_CREATED = artifact["bytes"], artifact["sha256"], artifact["created_at"]
    BRANCH = "maintenance/subject-migration-postcapture-" + str(RUN_ID) + "-" + str(ARTIFACT_ID) + "-control1"
    ZIP_ENDPOINT = API_ROOT + "/actions/artifacts/" + str(ARTIFACT_ID) + "/zip"
    METADATA_ENDPOINTS = (
        API_ROOT + "/actions/runs/" + str(RUN_ID) + "/attempts/" + str(ATTEMPT),
        API_ROOT + "/actions/jobs/" + str(JOB_ID),
        API_ROOT + "/actions/artifacts/" + str(ARTIFACT_ID),
    )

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


def selected_receipt(path):
    return path in REQUIRED_RECEIPTS or COMMAND_MEMBER.fullmatch(path) is not None


def strict_object(data):
    def pairs(items):
        value = {}
        for key, item in items:
            require(key not in value, "JSON_DUPLICATE_KEY")
            value[key] = item
        return value
    value = json.loads(data.decode("utf-8"), object_pairs_hook=pairs,
                       parse_constant=lambda _: (_ for _ in ()).throw(Stop("JSON_NONFINITE")))
    require(isinstance(value, dict), "RECEIPT_OBJECT")
    return value


def archive_census(archive, raw_bytes):
    infos = archive.infolist()
    require(0 < len(infos) <= MAX_ENTRIES, "ZIP_ENTRY_LIMIT")
    names, folded, regular, offsets = set(), set(), set(), set()
    declared, rows = 0, []
    for info in infos:
        name = info.orig_filename
        require(name == info.filename and re.fullmatch(r"[A-Za-z0-9_./-]+", name)
                and not name.startswith("/") and "\\" not in name and "\0" not in name,
                "ZIP_MEMBER_NAME")
        canonical = name[:-1] if name.endswith("/") else name
        pieces = canonical.split("/")
        require(canonical and all(x not in ("", ".", "..") for x in pieces)
                and len(pieces) <= 28 and len(name.encode("utf-8")) <= 4096
                and canonical not in names and canonical.casefold() not in folded,
                "ZIP_MEMBER_PATH_OR_DUPLICATE")
        require(canonical == BACKUP_PREFIX[:-1] or canonical.startswith(BACKUP_PREFIX)
                or canonical == STREAM_PREFIX[:-1] or canonical.startswith(STREAM_PREFIX),
                "ZIP_BACKUP_ROOT_SCOPE")
        names.add(canonical)
        folded.add(canonical.casefold())
        require(type(info.header_offset) is int and 0 <= info.header_offset < raw_bytes
                and info.header_offset not in offsets, "ZIP_LOCAL_HEADER_ALIAS")
        offsets.add(info.header_offset)
        mode = (info.external_attr >> 16) & 0xffff
        kind = stat.S_IFMT(mode)
        require(not info.flag_bits & 1
                and info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                "ZIP_ENCRYPTION_OR_METHOD")
        require(kind in (0, stat.S_IFREG, stat.S_IFDIR), "ZIP_SYMLINK_OR_SPECIAL")
        require(info.is_dir() == (kind == stat.S_IFDIR) if kind else True, "ZIP_DIRECTORY_TYPE")
        require(info.file_size <= MAX_MEMBER and info.compress_size <= raw_bytes, "ZIP_MEMBER_BOUND")
        if info.is_dir():
            require(info.file_size == 0 and info.CRC == 0, "ZIP_DIRECTORY_CONTENT")
        else:
            regular.add(canonical)
        declared += info.file_size
        require(declared <= MAX_EXPANDED, "ZIP_EXPANDED_LIMIT")
        rows.append({"path": name, "canonical_path": canonical, "directory": info.is_dir(),
            "declared_bytes": info.file_size, "compressed_bytes": info.compress_size,
            "crc32": "%08x" % info.CRC, "external_attr": info.external_attr,
            "zip_mode": format(mode, "06o"), "create_system": info.create_system,
            "date_time": list(info.date_time), "compression": info.compress_type,
            "header_offset": info.header_offset, "flags": info.flag_bits,
            "extra_base64": base64.b64encode(info.extra).decode("ascii"),
            "comment_base64": base64.b64encode(info.comment).decode("ascii")})
    require(regular and min(offsets) == 0, "ZIP_NO_PREFIX_OR_EMPTY_ARCHIVE")
    for name in names:
        pieces = name.split("/")
        require(not any("/".join(pieces[:i]) in regular for i in range(1, len(pieces))),
                "ZIP_FILE_PARENT_COLLISION")
    require(REQUIRED_RECEIPTS.issubset(regular), "EXACT_REQUIRED_RECEIPTS_MISSING")
    require(len(encode(rows)) <= MAX_CENTRAL_BYTES, "CENTRAL_METADATA_BOUND")
    return infos, rows, declared


def validate_receipts(selected, observed):
    require(REQUIRED_RECEIPTS.issubset(selected), "RECEIPTS_INCOMPLETE")
    require(len(selected) <= MAX_SELECTED_FILES
            and sum(len(v) for v in selected.values()) <= MAX_SELECTED_TOTAL, "SELECTED_TOTAL_BOUND")
    for name, data in selected.items():
        require(selected_receipt(name) and len(data) <= MAX_SELECTED_MEMBER, "SELECTED_SCOPE")
        data.decode("utf-8")
    delivery = strict_object(selected[COLLECTOR_PREFIX + "git-delivery.json"])
    require(delivery.get("status") == "REMOTE_EXACT_COMMIT_READBACK"
            and delivery.get("claim_commit") == ORIGINAL_CLAIM
            and delivery.get("final_commit") == ORIGINAL_DATA
            and delivery.get("git_push_attempts") == 2
            and delivery.get("native_acceptance_claimed") is False, "ORIGINAL_DELIVERY_BINDING")
    require(selected[STREAM_PREFIX + "outer-exit.txt"] == b"0\n"
            and selected[STREAM_PREFIX + "backup-exit.txt"] == b"0\n", "ORIGINAL_REAL_HOST_RETURNS")
    require(identity(selected[COLLECTOR_PREFIX + "capture-result.json"]) == ORIGINAL_CAPTURE_PIN,
            "ORIGINAL_CAPTURE_IDENTITY")
    require(observed.get(BACKUP_PREFIX + "retained/request-1/member-inventory.json")
            == ORIGINAL_INVENTORY_PIN, "ORIGINAL_MEMBER_INVENTORY_IDENTITY")
    data_tree = strict_object(selected[COLLECTOR_PREFIX + "data-tree-readback.json"])
    claim_tree = strict_object(selected[COLLECTOR_PREFIX + "claim-tree-readback.json"])
    require(data_tree.get("commit") == ORIGINAL_DATA and data_tree.get("parent") == ORIGINAL_CLAIM
            and data_tree.get("all_complete_local_bytes_match_Git_objects") is True,
            "ORIGINAL_DATA_TREE_RECEIPT")
    require(claim_tree.get("commit") == ORIGINAL_CLAIM
            and claim_tree.get("parent") == BACKUP_CONTROLLER
            and claim_tree.get("all_complete_local_bytes_match_Git_objects") is True,
            "ORIGINAL_CLAIM_TREE_RECEIPT")
    ledger = strict_object(selected[COLLECTOR_PREFIX + "complete-command-ledger.json"])
    commands = ledger.get("commands")
    require(isinstance(commands, list) and 0 < len(commands) <= 96, "COMMAND_LEDGER_BOUND")
    expected_members, observations, final_pushes = set(), [], []
    final_ref = "refs/heads/" + ORIGINAL_BRANCH
    for index, command in enumerate(commands):
        require(isinstance(command, dict) and isinstance(command.get("argv"), list)
                and 0 < len(command["argv"]) <= 128
                and all(isinstance(x, str) and len(x) <= 4096 and "\0" not in x for x in command["argv"])
                and type(command.get("exit_code")) is int, "COMMAND_RECORD_SHAPE")
        streams = {}
        for stream in ("stdout", "stderr"):
            descriptor = command.get(stream)
            require(isinstance(descriptor, dict), "COMMAND_STREAM_DESCRIPTOR")
            suffix = "commands/%03d.%s" % (index, stream)
            require(descriptor.get("path") == PRODUCER_OUTPUT + "/" + suffix,
                    "COMMAND_STREAM_ORIGINAL_PATH")
            member = COLLECTOR_PREFIX + suffix
            expected_members.add(member)
            require(member in selected, "COMMAND_STREAM_MISSING")
            data = selected[member]
            require({k: descriptor.get(k) for k in ("bytes", "sha256", "git_blob")} == identity(data),
                    "COMMAND_STREAM_FULL_IDENTITY")
            streams[stream] = data
        require(command["exit_code"] == 0, "ORIGINAL_GIT_COMMAND_NONZERO")
        argv = command["argv"]
        if argv[-5:] == ["push", "--porcelain", "--atomic", "origin", ORIGINAL_DATA + ":" + final_ref]:
            final_pushes.append(index)
        if argv[-4:] == ["ls-remote", "--exit-code", "origin", final_ref]:
            observations.append((index, streams["stdout"]))
    require({p for p in selected if COMMAND_MEMBER.fullmatch(p)} == expected_members,
            "NO_UNLEDGERED_COMMAND_STREAMS")
    require(len(final_pushes) == 1 and any(i > final_pushes[0]
            and data == (ORIGINAL_DATA + "\t" + final_ref + "\n").encode("ascii")
            for i, data in observations), "ORIGINAL_POSTPUSH_REMOTE_READBACK")
    backup = strict_object(selected[BACKUP_PREFIX + "backup-status.json"])
    files = backup.get("files")
    require(backup.get("status") == "COMPLETE_BOUNDED_LOCAL_ORIGINALS_AND_STATUS_COPY"
            and backup.get("private_originals_not_exported") == []
            and backup.get("native_acceptance_claimed") is False
            and backup.get("http_calls") == 0 and backup.get("git_calls") == 0
            and isinstance(files, list) and len(files) <= 512
            and backup.get("file_count") == len(files), "ORIGINAL_BACKUP_COMPLETENESS")
    seen, count = set(), 0
    for row in files:
        require(isinstance(row, dict) and isinstance(row.get("backup_path"), str)
                and row["backup_path"].startswith(PRODUCER_BACKUP + "/"), "BACKUP_SOURCE_PATH")
        relative = row["backup_path"][len(PRODUCER_BACKUP) + 1:]
        pieces = relative.split("/", 1)
        roots = {"collector": PRODUCER_OUTPUT, "streams": PRODUCER_TEMP + "/p196-native-custody-streams",
                 "retained": PRODUCER_WORKSPACE + "/retained"}
        require(len(pieces) == 2 and pieces[0] in roots
                and row.get("original_path") == roots[pieces[0]] + "/" + pieces[1],
                "BACKUP_ORIGINAL_TO_COPY_PATH")
        member = row["backup_path"][len(PRODUCER_TEMP) + 1:]
        require(member not in seen and member in observed, "BACKUP_FILE_CENSUS")
        seen.add(member)
        pin = {k: row.get(k) for k in ("bytes", "sha256", "git_blob")}
        require(pin == observed[member], "BACKUP_FILE_IDENTITY")
        count += pin["bytes"]
    require(seen == {p for p in observed if p.startswith(BACKUP_PREFIX)
            and p != BACKUP_PREFIX + "backup-status.json"}, "BACKUP_COMPLETE_FILE_CENSUS")
    require(count == backup.get("bytes"), "BACKUP_TOTAL_IDENTITY")
    return {"schema": "p196.collector-backup-postcapture.selected-receipt-validation.v1",
        "status": "ORIGINAL_PUBLICATION_AND_REAL_HOST_RETURN_RECEIPTS_VALIDATED",
        "collector_run_id": BACKUP_RUN, "collector_attempt": BACKUP_ATTEMPT,
        "collector_job_id": BACKUP_JOB, "collector_controller": BACKUP_CONTROLLER,
        "original_claim_commit": ORIGINAL_CLAIM, "original_data_commit": ORIGINAL_DATA,
        "outer_exit": 0, "backup_exit": 0, "command_count": len(commands),
        "selected_members": len(selected), "selected_bytes": sum(len(v) for v in selected.values()),
        "original_backup_files_authenticated": len(files),
        "native_acceptance_claimed": False,
        "scope": "Original collector publication and host-return DATA only; no mathematical acceptance."}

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
        require(r.get("schema") == "p196.collector-backup-postcapture.request.v1"
                and r.get("enabled") is True, "REQUEST_DISABLED_OR_SCHEMA")
        expected = {"repository": REPOSITORY, "branch": BRANCH, "control_parent": PARENT,
            "limits": {"expanded_bytes": MAX_EXPANDED, "member_bytes": MAX_MEMBER,
                       "entries": MAX_ENTRIES, "regular_members": EXPECTED_REGULAR,
                       "work_seconds": WORK_SECONDS, "total_seconds": TOTAL_SECONDS}}
        require(set(r) == {"schema", "enabled", "repository", "branch", "control_parent",
                           "input", "limits", "authorization", "independent_source_review"}, "REQUEST_EXACT_FIELDS")
        for key, value in expected.items():
            require(r.get(key) == value, "REQUEST_PIN_" + key.upper())
        authorization = r.get("authorization")
        require(isinstance(authorization, dict)
                and authorization.get("authorizer_task") == "/root"
                and authorization.get("action") == "READ_EXACT_COLLECTOR_BACKUP_RECEIPTS_DATA_ONLY"
                and authorization.get("backup_zip_prior_acquisitions") == 0
                and authorization.get("maximum_backup_zip_acquisitions") == 1
                and authorization.get("current_executor") == CURRENT_EXECUTOR
                and authorization.get("current_fence") == CURRENT_FENCE
                and isinstance(authorization.get("reference"), str)
                and bool(authorization["reference"].strip()), "ROOT_AUTHORIZATION")
        require(m.get("schema") == "p196.collector-backup-postcapture.control-manifest.v1"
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
        require(review.get("schema") == "p196.collector-backup-postcapture.independent-source-review.v1"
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
        require(re.fullmatch("[0-9a-f]{40}", self.head)
                and event.get("created") is True
                and event.get("deleted") is False
                and event.get("forced") is False
                and event.get("after") == self.head
                and event.get("ref") == "refs/heads/" + BRANCH
                and event.get("repository", {}).get("full_name") == REPOSITORY, "FIRST_PUSH_CONTEXT")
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
        require(shutil.disk_usage(self.output).free >= MIN_FREE
                and shutil.disk_usage(self.workspace).free >= MIN_FREE, "DISK_HEADROOM")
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
        intent = {"schema": "p196.collector-backup-postcapture.durable-intent.v1",
            "status": "INTENT_ONLY_NO_ORIGINAL_ZIP_GET_YET", "request_number": 1,
            "repository": REPOSITORY, "branch": BRANCH, "expected_parent": self.head,
            "request": identity(self.request_raw), "manifest": identity(self.manifest_raw),
            "source": self.control_identities[SOURCE], "backup_producer_run": RUN_ID, "attempt": ATTEMPT,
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

    def scan_and_retain(self, raw):
        selected, observed, total_selected = {}, {}, 0
        with zipfile.ZipFile(io.BytesIO(raw), "r") as archive:
            infos, directory_rows, declared = archive_census(archive, len(raw))
            no_secrets(archive.comment, self.token)
            for info in infos:
                no_secrets(info.extra, self.token)
                no_secrets(info.comment, self.token)
            central = {"schema": "p196.collector-backup-postcapture.central-inventory.v1",
                "status": "COMPLETE_CENTRAL_CENSUS_BEFORE_MEMBER_READ",
                "raw_zip": self.zip_identity, "entries": directory_rows,
                "declared_expanded_bytes": declared,
                "archive_comment_base64": base64.b64encode(archive.comment).decode("ascii")}
            no_secrets(encode(central), self.token)
            require(len(encode(central)) <= MAX_CENTRAL_BYTES, "CENTRAL_METADATA_BOUND")
            write_json(self.retained, self.retained / "request-1" / "central-inventory.json", central)
            for index, (info, row) in enumerate(zip(infos, directory_rows)):
                self.remaining()
                if info.is_dir():
                    self.member_rows.append({**row, "member_read_status": "EMPTY_DIRECTORY_METADATA"})
                    continue
                name = row["canonical_path"]
                chosen = selected_receipt(name)
                if chosen:
                    require(info.file_size <= MAX_SELECTED_MEMBER, "SELECTED_MEMBER_BOUND")
                    total_selected += info.file_size
                    require(total_selected <= MAX_SELECTED_TOTAL
                            and len(selected) < MAX_SELECTED_FILES, "SELECTED_TOTAL_BOUND")
                sha = hashlib.sha256()
                git = hashlib.sha1(b"blob " + str(info.file_size).encode("ascii") + b"\0")
                count, crc, chunks = 0, 0, []
                with archive.open(info, "r") as stream:
                    while True:
                        self.remaining()
                        chunk = stream.read(min(CHUNK, info.file_size - count + 1))
                        if not chunk:
                            break
                        require(count + len(chunk) <= info.file_size, "MEMBER_ACTUAL_LIMIT")
                        count += len(chunk)
                        crc = zlib.crc32(chunk, crc)
                        sha.update(chunk)
                        git.update(chunk)
                        if chosen:
                            chunks.append(chunk)
                require(count == info.file_size and crc & 0xffffffff == info.CRC, "MEMBER_SIZE_OR_CRC")
                pin = {"bytes": count, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}
                observed[name] = pin
                if chosen:
                    data = b"".join(chunks)
                    require(identity(data) == pin, "SELECTED_MEMORY_IDENTITY")
                    no_secrets(data, self.token)
                    data.decode("utf-8")
                    selected[name] = data
                    saved = write_new(self.retained,
                        self.retained / "request-1" / "members" / ("%04d.body" % index), data)
                    self.member_rows.append({**row, "member_read_status": "SELECTED_COMPLETE_SIZE_CRC_HASH_READBACK",
                        "complete_body": saved, "text_encoding": "utf-8",
                        "original_member_metadata_preserved": True, "new_storage_mode": "0644"})
                else:
                    self.member_rows.append({**row, "member_read_status": "COMPLETE_SIZE_CRC_HASH_NOT_EXTRACTED",
                        "observed_identity": pin, "body_exported": False,
                        "original_member_metadata_preserved": True})
            require(len(self.member_rows) == len(infos)
                    and sum(r["declared_bytes"] for r in self.member_rows) == declared,
                    "COMPLETE_OBSERVED_MEMBER_CENSUS")
        inventory = {"schema": "p196.collector-backup-postcapture.member-inventory.v1",
            "status": "COMPLETE_CENSUS_SELECTED_RECEIPTS_ONLY",
            "raw_zip": self.zip_identity, "members": self.member_rows,
            "regular_members": len(observed), "actual_expanded_bytes": declared,
            "selected_members": len(selected), "selected_bytes": total_selected,
            "raw_zip_exported_to_Git": False, "nonselected_bodies_exported": False,
            "original_modes_metadata_only": True, "native_acceptance_claimed": False}
        no_secrets(encode(inventory), self.token)
        write_json(self.retained, self.retained / "request-1" / "member-inventory.json", inventory)
        validation = validate_receipts(selected, observed)
        write_json(self.retained, self.retained / "request-1" / "selected-validation.json", validation)
        # Unselected bodies and nested original ZIPs are never exported by this reader.
        self.completed_zip_privacy_check = False
        self.capture_passed = True

    def finish(self):
        prefix = self.output / f"original-{ARTIFACT_ID}.zip.prefix"
        private_prefix = None
        if prefix.exists():
            data = read_regular(prefix, ZIP_BYTES)
            private_prefix = {"path": str(prefix), **identity(data),
                "mode": format(stat.S_IMODE(prefix.lstat().st_mode), "04o"),
                "status": "PRIVATE_LOCAL_PREFIX_NEVER_EXPORTED_BY_FINISH"}
        result = {"schema": "p196.collector-backup-postcapture.capture-result.v1",
            "status": "SELECTED_POSTCAPTURE_DATA_EXPORTED_NO_NATIVE_ACCEPTANCE"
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
            "request_subject": "DISTINCT_COLLECTOR_BACKUP_ARTIFACT",
            "producer_original_zip_requests": 0, "producer_log_requests": 0,
            "raw_archive_in_Git": False, "nonselected_bodies_in_Git": False,
            "opaque_original_artifact_backup": self.opaque_original_backup}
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
        summary = os.environ.get("GITHUB_STEP_SUMMARY")
        if summary:
            with open(summary, "a", encoding="utf-8") as stream:
                stream.write("## Collector backup receipt custody\n\n")
                stream.write("Claim commit: " + (self.claim or "NONE") + "\n\n")
                stream.write("Final custody commit: " + (self.final_commit or "NONE") + "\n\n")
                stream.write("Native acceptance: false. Original ZIP request initiations: " + str(self.original_zip_gets) + ".\n")
        return 0 if self.capture_passed and self.error is None and self.final_commit else 1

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
                            raw_zip_name = path.name in (f"original-{ARTIFACT_ID}.zip", f"original-{ARTIFACT_ID}.zip.prefix", "failed-original-prefix.bin")
                            read_limit = ZIP_BYTES if raw_zip_name else MAX_MEMBER
                            require(stat.S_ISREG(st.st_mode) and st.st_size <= read_limit, "BACKUP_FILE_TYPE_SIZE")
                            total += st.st_size
                            require(total <= 64 * 1024**2, "BACKUP_AGGREGATE")
                            data = read_regular(path, read_limit)
                            if raw_zip_name:
                                withheld_originals.append({"path": str(path), **identity(data),
                                    "mode": format(stat.S_IMODE(st.st_mode), "04o"),
                                    "status": "RAW_ARCHIVE_EXCLUDED_FROM_SANITIZED_BACKUP"})
                                continue
                            no_secrets(data, token)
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
