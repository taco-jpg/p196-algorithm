#!/usr/bin/env python3
"""DATA-only isolated14 streaming custody. One exact artifact per fresh Root grant."""
import argparse
import ast
import base64
import calendar
import codecs
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import shutil
import signal
import ssl
import stat
import subprocess
import sys
import time
import types
import urllib.error
import urllib.parse
import urllib.request
import zipfile
import zlib

REPOSITORY = "taco-jpg/p196-algorithm"
REPOSITORY_ID = 1417407400
PARENT = "682d49d01b369983335b0ed353319161e884b9f0"
CURRENT_EXECUTOR, CURRENT_FENCE = "830", 35
INITIAL_TRANSFER_CONTEXT = None
TARGETS = json.loads("{\"18156531471\":{\"id\":18156531471,\"name\":\"isolated14-bootstrap-52548706410-1\",\"bytes\":53647,\"sha256\":\"c2d42f5288ecce8a98de9cb5c7b0cf32fabd6ef6d4eb8a4271953ae46d5ea6ae\",\"created_at\":\"2026-12-29T15:11:47Z\",\"expires_at\":\"2027-01-05T15:11:46Z\",\"kind\":\"bootstrap\"},\"18155058712\":{\"id\":18155058712,\"name\":\"isolated14-complete-52548706410-1\",\"bytes\":545747612,\"sha256\":\"627d2b1e16cb57d2b6e3ef214d9224e46b212570f4f579b798d0f8e0bb4c332a\",\"created_at\":\"2026-12-29T15:11:53Z\",\"expires_at\":\"2027-01-05T15:11:48Z\",\"kind\":\"complete\"}}")
EXPECTED_PRODUCER_STEPS = json.loads("[{\"name\":\"Set up job\",\"conclusion\":\"success\"},{\"name\":\"Exact isolated controller checkout\",\"conclusion\":\"success\"},{\"name\":\"Whole source envelope and syntax preflight\",\"conclusion\":\"success\"},{\"name\":\"Twenty-two actual wrapper tests and bounded isolated verification\",\"conclusion\":\"success\"},{\"name\":\"Admit complete publication within the unchanged bounds\",\"conclusion\":\"success\"},{\"name\":\"Preserve complete bootstrap streams and true exit\",\"conclusion\":\"success\"},{\"name\":\"Preserve full original runtime archive, all native objects, and all raw evidence\",\"conclusion\":\"success\"},{\"name\":\"Post Exact isolated controller checkout\",\"conclusion\":\"success\"},{\"name\":\"Complete job\",\"conclusion\":\"success\"}]")
OBJECT_PATHS = frozenset(json.loads("[\"project/objects/P196/Foundations/LychrelDigitSums.olean\",\"project/objects/P196/Foundations/LychrelDigitSums.ilean\",\"project/objects/P196/Direct196Nongrowth/KFourPositiveSecondCore.olean\",\"project/objects/P196/Direct196Nongrowth/KFourPositiveSecondCore.ilean\",\"project/objects/P196/Direct196Nongrowth/KFourPositiveContinuationCore.olean\",\"project/objects/P196/Direct196Nongrowth/KFourPositiveContinuationCore.ilean\",\"project/objects/P196/Direct196Nongrowth/KFourUnitFourPositiveInteriorCore.olean\",\"project/objects/P196/Direct196Nongrowth/KFourUnitFourPositiveInteriorCore.ilean\",\"project/objects/P196/Direct196Nongrowth/KFourPositiveResetCore.olean\",\"project/objects/P196/Direct196Nongrowth/KFourPositiveResetCore.ilean\",\"project/objects/P196/Direct196Nongrowth/KFourPositiveQuartetCore.olean\",\"project/objects/P196/Direct196Nongrowth/KFourPositiveQuartetCore.ilean\",\"project/objects/P196/Direct196Nongrowth/KFourPositiveExitResetCore.olean\",\"project/objects/P196/Direct196Nongrowth/KFourPositiveExitResetCore.ilean\",\"project/objects/P196/Direct196Nongrowth/KFourPositiveSmallExitCore.olean\",\"project/objects/P196/Direct196Nongrowth/KFourPositiveSmallExitCore.ilean\",\"project/objects/P196/Direct196Nongrowth/KFourUnitFourExitSixCore.olean\",\"project/objects/P196/Direct196Nongrowth/KFourUnitFourExitSixCore.ilean\",\"project/objects/P196/Direct196Nongrowth/KFourUnitFourCoupledExitCore.olean\",\"project/objects/P196/Direct196Nongrowth/KFourUnitFourCoupledExitCore.ilean\",\"project/objects/P196/Direct196Nongrowth/KFourUnitFourSmallCouplingCore.olean\",\"project/objects/P196/Direct196Nongrowth/KFourUnitFourSmallCouplingCore.ilean\",\"project/objects/P196/Prefixes/Decimal196/Prefix739/PalindromeBridge.olean\",\"project/objects/P196/Prefixes/Decimal196/Prefix739/PalindromeBridge.ilean\",\"project/objects/P196/Direct196Nongrowth/KFourOuterStepImage.olean\",\"project/objects/P196/Direct196Nongrowth/KFourOuterStepImage.ilean\",\"project/objects/P196/Direct196Nongrowth/KFourUnitFourReverseDepartureCore.olean\",\"project/objects/P196/Direct196Nongrowth/KFourUnitFourReverseDepartureCore.ilean\",\"project/objects/audits/KFourPositiveSecondCore/ImportedAudit.olean\",\"project/objects/audits/KFourPositiveSecondCore/ImportedAudit.ilean\",\"project/objects/audits/KFourPositiveContinuationCore/ImportedAudit.olean\",\"project/objects/audits/KFourPositiveContinuationCore/ImportedAudit.ilean\",\"project/objects/audits/KFourUnitFourPositiveInteriorCore/ImportedAudit.olean\",\"project/objects/audits/KFourUnitFourPositiveInteriorCore/ImportedAudit.ilean\",\"project/objects/audits/KFourPositiveResetCore/ImportedAudit.olean\",\"project/objects/audits/KFourPositiveResetCore/ImportedAudit.ilean\",\"project/objects/audits/KFourPositiveQuartetCore/ImportedAudit.olean\",\"project/objects/audits/KFourPositiveQuartetCore/ImportedAudit.ilean\",\"project/objects/audits/KFourPositiveExitResetCore/ImportedAudit.olean\",\"project/objects/audits/KFourPositiveExitResetCore/ImportedAudit.ilean\",\"project/objects/audits/KFourPositiveSmallExitCore/ImportedAudit.olean\",\"project/objects/audits/KFourPositiveSmallExitCore/ImportedAudit.ilean\",\"project/objects/audits/KFourUnitFourExitSixCore/ImportedAudit.olean\",\"project/objects/audits/KFourUnitFourExitSixCore/ImportedAudit.ilean\",\"project/objects/audits/KFourUnitFourCoupledExitCore/ImportedAudit.olean\",\"project/objects/audits/KFourUnitFourCoupledExitCore/ImportedAudit.ilean\",\"project/objects/audits/KFourUnitFourSmallCouplingCore/ImportedAudit.olean\",\"project/objects/audits/KFourUnitFourSmallCouplingCore/ImportedAudit.ilean\",\"project/objects/audits/KFourOuterStepImage/ImportedAudit.olean\",\"project/objects/audits/KFourOuterStepImage/ImportedAudit.ilean\",\"project/objects/audits/KFourUnitFourReverseDepartureCore/ImportedAudit.olean\",\"project/objects/audits/KFourUnitFourReverseDepartureCore/ImportedAudit.ilean\"]"))
COMMAND_LABELS = json.loads("[\"00-version\",\"compile-00\",\"compile-01\",\"compile-02\",\"compile-03\",\"compile-04\",\"compile-05\",\"compile-06\",\"compile-07\",\"compile-08\",\"compile-09\",\"compile-10\",\"compile-11\",\"compile-12\",\"compile-13\",\"replay-00\",\"replay-01\",\"replay-02\",\"replay-03\",\"replay-04\",\"replay-05\",\"replay-06\",\"replay-07\",\"replay-08\",\"replay-09\",\"replay-10\",\"replay-11\",\"replay-12\",\"replay-13\",\"audit-00\",\"audit-01\",\"audit-02\",\"audit-03\",\"audit-04\",\"audit-05\",\"audit-06\",\"audit-07\",\"audit-08\",\"audit-09\",\"audit-10\",\"audit-11\"]")
AXIOM_OBSERVATION_DOMAIN = json.loads("[[\"P196.Foundations.LychrelDigitSums\",\"compile\"],[\"P196.Direct196Nongrowth.KFourPositiveSecondCore\",\"compile\"],[\"P196.Direct196Nongrowth.KFourPositiveContinuationCore\",\"compile\"],[\"P196.Direct196Nongrowth.KFourUnitFourPositiveInteriorCore\",\"compile\"],[\"P196.Direct196Nongrowth.KFourPositiveResetCore\",\"compile\"],[\"P196.Direct196Nongrowth.KFourPositiveQuartetCore\",\"compile\"],[\"P196.Direct196Nongrowth.KFourPositiveExitResetCore\",\"compile\"],[\"P196.Direct196Nongrowth.KFourPositiveSmallExitCore\",\"compile\"],[\"P196.Direct196Nongrowth.KFourUnitFourExitSixCore\",\"compile\"],[\"P196.Direct196Nongrowth.KFourUnitFourCoupledExitCore\",\"compile\"],[\"P196.Direct196Nongrowth.KFourUnitFourSmallCouplingCore\",\"compile\"],[\"P196.Prefixes.Decimal196.Prefix739.PalindromeBridge\",\"compile\"],[\"P196.Direct196Nongrowth.KFourOuterStepImage\",\"compile\"],[\"P196.Direct196Nongrowth.KFourUnitFourReverseDepartureCore\",\"compile\"],[\"P196.Direct196Nongrowth.KFourPositiveSecondCore\",\"imported-audit\"],[\"P196.Direct196Nongrowth.KFourPositiveContinuationCore\",\"imported-audit\"],[\"P196.Direct196Nongrowth.KFourUnitFourPositiveInteriorCore\",\"imported-audit\"],[\"P196.Direct196Nongrowth.KFourPositiveResetCore\",\"imported-audit\"],[\"P196.Direct196Nongrowth.KFourPositiveQuartetCore\",\"imported-audit\"],[\"P196.Direct196Nongrowth.KFourPositiveExitResetCore\",\"imported-audit\"],[\"P196.Direct196Nongrowth.KFourPositiveSmallExitCore\",\"imported-audit\"],[\"P196.Direct196Nongrowth.KFourUnitFourExitSixCore\",\"imported-audit\"],[\"P196.Direct196Nongrowth.KFourUnitFourCoupledExitCore\",\"imported-audit\"],[\"P196.Direct196Nongrowth.KFourUnitFourSmallCouplingCore\",\"imported-audit\"],[\"P196.Direct196Nongrowth.KFourOuterStepImage\",\"imported-audit\"],[\"P196.Direct196Nongrowth.KFourUnitFourReverseDepartureCore\",\"imported-audit\"]]")
CHECKER_IDENTITY = json.loads("{\"bytes\":154840392,\"sha256\":\"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9\",\"git_blob\":\"a7fa18115acdb60eb49cd24ca18c66b7f6222b4d\"}")
PRODUCER_COMMIT = "651382c163a3b214e4f1e2cf861f6fb68578b7cd"
PRODUCER_TREE = "cf082322f9c347e1f76aa9721afd4efe9a42644c"
PROJECT_COMMIT = "78147e95f45fe5cc15e26f446ab09c424e88172b"
PROJECT_TREE = "73eda3b9ef4df08b368119cf554453ee7198faaf"
STREAM_ENGINE_PIN = json.loads("{\"bytes\":16955,\"sha256\":\"792545bd0ca214d4b60ed8e30f1ffbd89368e21df686a43726d4e7acb77a1308\",\"git_blob\":\"deded200f89e5fe88030a9b1252ba5b448652604\"}")
BRANCH = RUN_ID = ATTEMPT = JOB_ID = CONTROLLER = SOURCE_CANDIDATE = None
NATIVE_BRANCH = ARTIFACT_ID = ARTIFACT_NAME = ZIP_BYTES = ZIP_SHA256 = ARTIFACT_CREATED = None
INPUT = OPAQUE_BACKUP = STREAM = None
OPAQUE_BACKUP_DIRECTORY = "p196-isolated14-opaque-original-backup"
JOB_SECONDS = 75 * 60
OPAQUE_BACKUP_EXPIRY_MARGIN = 86400 + JOB_SECONDS
WORK_SECONDS, TOTAL_SECONDS = 1800, 2100
MAX_EXPANDED, MAX_MEMBER, MAX_ENTRIES = 3 * 1024**3, 1024**3, 25600
MAX_REGULAR = 1024
MAX_ARCHIVE = 545747612
EXPECTED_REGULAR = None
MAX_JSON, MAX_COMMAND, CHUNK = 2 * 1024**2, 1024**2, 64 * 1024
MAX_REVIEW_FILE, MAX_REVIEW_TEXT = 32 * 1024**2, 128 * 1024**2
MAX_GIT_FILE, MAX_GIT_BYTES, MAX_GIT_FILES = 2 * 1024**2, 192 * 1024**2, 2048
MAX_INVENTORY = 48 * 1024**2
MIN_FREE = 2 * MAX_ARCHIVE + 4 * MAX_GIT_BYTES + 512 * 1024**2
ACTIVE_MAX_EXPANDED, ACTIVE_BACKUP_BYTES, ACTIVE_MIN_FREE = MAX_EXPANDED, MAX_GIT_BYTES, MIN_FREE
WORKFLOW = ".github/workflows/isolated14-original-stream-custody.yml"
SOURCE = "controls/collect_isolated14_zip.py"
STREAM_SOURCE = "controls/stream_archive.py"
REQUEST = "controls/request.json"
MANIFEST = "controls/source-manifest.json"
REVIEW = "controls/independent-source-review.json"
TEST = "controls/test_stream_custody.py"
CONTROL_PATHS = {WORKFLOW, SOURCE, STREAM_SOURCE, REQUEST, MANIFEST, REVIEW, TEST}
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
    # Reserve the entire finite streaming job plus one conservative UTC day.
    require(time.time() + days * 86400 + OPAQUE_BACKUP_EXPIRY_MARGIN <= expiry_seconds,
            "OPAQUE_BACKUP_RETENTION_EXCEEDS_ORIGINAL_EXPIRY")
    return capability

def capacity_profile(request, value, opaque_backup):
    """One separately authorized artifact, with a fixed producer envelope."""
    expected = {"archive_bytes": value["artifact"]["bytes"],
        "expanded_bytes": MAX_EXPANDED, "member_bytes": MAX_MEMBER,
        "entries": MAX_ENTRIES, "maximum_regular_members": MAX_REGULAR,
        "regular_members": None, "central_bytes": 16 * 1024**2,
        "local_metadata_bytes": 16 * 1024**2,
        "review_file_bytes": MAX_REVIEW_FILE, "review_text_bytes": MAX_REVIEW_TEXT,
        "git_file_bytes": MAX_GIT_FILE, "git_total_bytes": MAX_GIT_BYTES,
        "git_files": MAX_GIT_FILES, "work_seconds": WORK_SECONDS,
        "total_seconds": TOTAL_SECONDS, "job_seconds": JOB_SECONDS,
        "address_space_bytes": 1024**3, "stack_bytes": 64 * 1024**2,
        "CPU_soft_seconds": 1800, "CPU_hard_seconds": 1801}
    actual = request.get("limits")
    require(isinstance(actual, dict) and actual == expected
            and all(type(actual[k]) is type(v) for k, v in expected.items()),
            "CAPACITY_PROFILE_EXACT")
    require(opaque_backup is not None, "STREAMING_REQUIRES_OPAQUE_ORIGINAL")
    return MAX_EXPANDED, MAX_GIT_BYTES, MIN_FREE

def bind_input(request):
    """Validate bounded DATA before deriving endpoints; independent review binds its exact bytes."""
    global INITIAL_TRANSFER_CONTEXT, INPUT, OPAQUE_BACKUP, BRANCH, RUN_ID, ATTEMPT, JOB_ID, CONTROLLER, SOURCE_CANDIDATE
    global NATIVE_BRANCH, ARTIFACT_ID, ARTIFACT_NAME, ZIP_BYTES, ZIP_SHA256, ARTIFACT_CREATED
    global ZIP_ENDPOINT, METADATA_ENDPOINTS
    global ACTIVE_MAX_EXPANDED, ACTIVE_BACKUP_BYTES, ACTIVE_MIN_FREE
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
    require(value["evidence_kind"] in ("isolated14-complete", "isolated14-bootstrap"), "INPUT_KIND")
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
    selected = TARGETS.get(str(artifact["id"]))
    require(selected is not None and artifact == {k: selected[k] for k in
            ("id", "name", "bytes", "sha256", "created_at")}, "FIXED_ARTIFACT_SELECTOR")
    require(value["evidence_kind"] == "isolated14-" + selected["kind"]
            and value["run_id"] == 52548706410 and value["attempt"] == 1
            and value["job_id"] == 162585059402 and value["job_name"] == "isolated"
            and value["controller"] == PRODUCER_COMMIT
            and value["source_candidate"] == PROJECT_COMMIT and value["source_tree"] == PROJECT_TREE
            and value["head_branch"] == "maintenance/subject-migration-isolated-k-four-unit-four301"
            and value["run_conclusion"] == value["job_conclusion"] == "success"
            and value["expected_steps"] == EXPECTED_PRODUCER_STEPS, "FIXED_PRODUCER_SELECTOR")
    INITIAL_TRANSFER_CONTEXT = {
        "schema": "p196.isolated14.single-artifact-streaming-scope.v1",
        "repository": REPOSITORY, "run_id": 52548706410, "attempt": 1,
        "job_id": 162585059402, "controller": PRODUCER_COMMIT,
        "controller_tree": PRODUCER_TREE, "source_candidate": PROJECT_COMMIT,
        "source_tree": PROJECT_TREE, "artifact": selected,
        "old_target_budgets_remain_closed": True, "other_artifact_budget_shared": False,
        "original_ZIP_prior_acquisitions": 0, "original_LOG_prior_acquisitions": 0,
        "maximum_initial_ZIP_acquisitions": 1, "maximum_initial_LOG_acquisitions": 0,
        "maximum_signed_delivery_initiations": 1, "reuse_of_prior_authority": False,
        "reset_of_prior_budget": False, "automatic_retry": False,
        "native_acceptance": False}
    OPAQUE_BACKUP = opaque_backup_contract(value)
    require(OPAQUE_BACKUP is not None
            and OPAQUE_BACKUP["original_expires_at"] == selected["expires_at"],
            "FIXED_OPAQUE_ORIGINAL_EXPIRY")
    ACTIVE_MAX_EXPANDED, ACTIVE_BACKUP_BYTES, ACTIVE_MIN_FREE = capacity_profile(request, value, OPAQUE_BACKUP)
    INPUT = value
    RUN_ID, ATTEMPT, JOB_ID = value["run_id"], value["attempt"], value["job_id"]
    CONTROLLER, SOURCE_CANDIDATE = value["controller"], value["source_candidate"]
    NATIVE_BRANCH = value["head_branch"]
    ARTIFACT_ID, ARTIFACT_NAME = artifact["id"], artifact["name"]
    ZIP_BYTES, ZIP_SHA256, ARTIFACT_CREATED = artifact["bytes"], artifact["sha256"], artifact["created_at"]
    BRANCH = "maintenance/subject-migration-evidence-custody-" + str(RUN_ID) + "-" + str(ARTIFACT_ID) + "-isolated14-stream-control2"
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


def strict_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "DUPLICATE_JSON_KEY")
            result[key] = value
        return result
    def reject(value):
        raise Stop("NONFINITE_JSON_VALUE")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs, parse_constant=reject)

def grant_time(value):
    require(isinstance(value, str)
            and re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z", value),
            "GRANT_TIME_FORMAT")
    return calendar.timegm(time.strptime(value, "%Y-%m-%dT%H:%M:%SZ"))

def check_grant(request, reserve=0):
    authorization = request["authorization"]
    require(isinstance(authorization, dict), "GENUINE_AUTHORITY_REQUIRED")
    issued, expires = grant_time(authorization["issued_at"]), grant_time(authorization["expires_at"])
    require(issued <= time.time() and time.time() + reserve <= expires
            and 0 < expires - issued <= 24 * 3600, "GRANT_TIME_WINDOW")

def load_stream_engine(workspace):
    global STREAM
    raw = read_regular(workspace / STREAM_SOURCE, MAX_JSON)
    require(identity(raw) == STREAM_ENGINE_PIN, "EXACT_STREAM_ENGINE")
    ast.parse(raw.decode("utf-8"), filename=STREAM_SOURCE)
    module = types.ModuleType("p196_isolated14_stream_archive")
    module.__file__ = str(workspace / STREAM_SOURCE)
    exec(compile(raw, module.__file__, "exec"), module.__dict__)
    STREAM = module
    return module

def split_retained(root, relative, raw):
    require(len(raw) <= MAX_INVENTORY, "COMPLETE_METADATA_BOUND")
    parts = []
    for index in range(0, len(raw), MAX_GIT_FILE):
        piece = raw[index:index + MAX_GIT_FILE]
        name = relative + "/part-%04d.bin" % (index // MAX_GIT_FILE)
        saved = write_new(root, root / name, piece)
        parts.append({"path": name, "offset": index, **identity(piece)})
    require(sum(x["bytes"] for x in parts) == len(raw), "COMPLETE_PART_EXTENT")
    return {"identity": identity(raw), "parts": parts, "complete": True}

def public_inventory(root, token):
    count, total, rows = 0, 0, []
    for directory, dirs, files in os.walk(root, followlinks=False):
        for name in dirs:
            observed = (Path(directory) / name).lstat()
            require(stat.S_ISDIR(observed.st_mode) and observed.st_uid == os.getuid(),
                    "PUBLIC_DIRECTORY_TYPE")
        for name in files:
            path = Path(directory) / name
            observed = path.lstat()
            require(observed.st_nlink == 1 and observed.st_uid == os.getuid(),
                    "PUBLIC_FILE_OWNER_LINK")
            raw = read_regular(path, MAX_GIT_FILE)
            no_secrets(raw, token)
            count += 1
            total += len(raw)
            require(count <= MAX_GIT_FILES and total <= MAX_GIT_BYTES, "PUBLIC_COMPLETE_BOUND")
            rows.append({"path": path.relative_to(root).as_posix(), **identity(raw)})
    return {"count": count, "bytes": total, "files": sorted(rows, key=lambda r: r["path"])}

def resource_limits():
    resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))
    resource.setrlimit(resource.RLIMIT_STACK, (64 * 1024**2, 64 * 1024**2))
    resource.setrlimit(resource.RLIMIT_CPU, (1800, 1801))
    resource.setrlimit(resource.RLIMIT_FSIZE, (MAX_ARCHIVE, MAX_ARCHIVE))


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
        require(self.token and len(self.token) <= 8192 and "\n" not in self.token and "\r" not in self.token, "MISSING_TOKEN")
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
        self.request, self.manifest = strict_json(self.request_raw), strict_json(self.manifest_raw)
        load_stream_engine(self.workspace)
        self.inventory_descriptor = None
        self.completed_member_descriptors = []
        self.review_text_bytes = 0
        self.output_join = None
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
        public_inventory(self.retained, self.token)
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
            require(not path.endswith(".zip") and "/objects/" not in path,
                    "ORIGINAL_BINARY_GIT_EXPORT_FORBIDDEN")
            data = read_regular(self.workspace / path, MAX_GIT_FILE)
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
        require(r.get("schema") == "p196.isolated14-original-stream-custody.request.v1"
                and r.get("enabled") is True, "REQUEST_DISABLED_OR_SCHEMA")
        expected = {"repository": REPOSITORY, "branch": BRANCH, "control_parent": PARENT,
            "limits": r["limits"]}
        require(set(r) == {"schema", "enabled", "repository", "branch", "control_parent",
                           "input", "limits", "authorization", "independent_source_review"}, "REQUEST_EXACT_FIELDS")
        for key, value in expected.items():
            require(r.get(key) == value, "REQUEST_PIN_" + key.upper())
        capacity_profile(r, INPUT, OPAQUE_BACKUP)
        authorization = r.get("authorization")
        require(isinstance(authorization, dict)
                and authorization.get("authorizer_task") == "/root"
                and authorization.get("action") == "COLLECT_SINGLE_ISOLATED14_ZIP_STREAMING_DATA_ONLY"
                and type(authorization.get("original_zip_prior_acquisitions")) is int
                and authorization.get("original_zip_prior_acquisitions") == 0
                and type(authorization.get("maximum_original_zip_acquisitions")) is int
                and authorization.get("maximum_original_zip_acquisitions") == 1
                and encode(authorization.get("initial_transfer")) == encode(INITIAL_TRANSFER_CONTEXT)
                and authorization.get("current_executor") == CURRENT_EXECUTOR
                and authorization.get("current_fence") == CURRENT_FENCE
                and isinstance(authorization.get("reference"), str)
                and bool(authorization["reference"].strip()), "ROOT_AUTHORIZATION")
        require(set(authorization) == {
            "authorizer_task", "action", "reference", "current_executor", "current_fence",
            "assembly_fence", "organization_fence", "scope_lease_receipts",
            "original_zip_prior_acquisitions", "maximum_original_zip_acquisitions",
            "original_log_prior_acquisitions", "maximum_original_log_acquisitions",
            "maximum_delivery_initiations", "initial_transfer", "issued_at", "expires_at"},
            "AUTHORIZATION_EXACT_FIELDS")
        require(type(authorization["assembly_fence"]) is int and authorization["assembly_fence"] == 33
                and type(authorization["organization_fence"]) is int and authorization["organization_fence"] == 39
                and type(authorization["current_fence"]) is int
                and type(authorization["original_log_prior_acquisitions"]) is int
                and authorization["original_log_prior_acquisitions"] == 0
                and type(authorization["maximum_original_log_acquisitions"]) is int
                and authorization["maximum_original_log_acquisitions"] == 0
                and type(authorization["maximum_delivery_initiations"]) is int
                and authorization["maximum_delivery_initiations"] == 1, "AUTHORIZATION_FINITE_SCOPE")
        leases = authorization["scope_lease_receipts"]
        require(isinstance(leases, dict) and set(leases) == {"assembly", "transport", "organization"},
                "AUTHORIZATION_LEASES")
        for pin in leases.values():
            require(isinstance(pin, dict) and set(pin) == {"bytes", "sha256", "git_blob"}
                    and type(pin["bytes"]) is int and 0 < pin["bytes"] <= MAX_JSON
                    and isinstance(pin["sha256"], str) and re.fullmatch("[0-9a-f]{64}", pin["sha256"])
                    and isinstance(pin["git_blob"], str) and re.fullmatch("[0-9a-f]{40}", pin["git_blob"]),
                    "AUTHORIZATION_LEASE_PIN")
        require(OPAQUE_BACKUP["root_authorization_reference"] == authorization["reference"],
                "OPAQUE_AUTHORITY_REFERENCE_JOIN")
        check_grant(r, JOB_SECONDS)
        require(m.get("schema") == "p196.isolated14-original-stream-custody.control-manifest.v1"
                and m.get("activation") == "ROOT_BOUND_AFTER_INDEPENDENT_REVIEW", "MANIFEST_UNBOUND")
        require(set(m.get("files", {})) == CONTROL_PATHS - {MANIFEST}, "MANIFEST_EXACT_FILES")
        self.control_identities = {}
        for path, descriptor in m["files"].items():
            observed_control = (self.workspace / path).lstat()
            require(observed_control.st_nlink == 1 and observed_control.st_uid == os.getuid(),
                    "CONTROL_OWNER_SINGLE_LINK")
            data = read_regular(self.workspace / path, MAX_JSON)
            require(identity(data) == descriptor, "CONTROL_BODY_PIN")
            self.control_identities[path] = identity(data)
        require(self.request_path == self.workspace / REQUEST
                and self.manifest_path == self.workspace / MANIFEST
                and Path(__file__).resolve(strict=True) == self.workspace / SOURCE, "FIXED_SOURCE_PATHS")
        review_raw = read_regular(self.workspace / REVIEW, MAX_JSON)
        require(r.get("independent_source_review") == identity(review_raw), "REVIEW_DESCRIPTOR")
        review = strict_json(review_raw)
        require(review.get("schema") == "p196.isolated14-original-stream-custody.independent-source-review.v1"
                and review.get("status") == "PASS" and review.get("purpose") == "SOURCE_CONTROL"
                and review.get("reviewer_task") in ALLOWED_REVIEWERS
                and review.get("actual_source_read") is True
                and review.get("native_acceptance_claimed") is False
                and bool(review.get("evidence")), "INDEPENDENT_REVIEW")
        require(review.get("subject") == {"source": self.control_identities[SOURCE],
                "workflow": self.control_identities[WORKFLOW],
                "tests": self.control_identities[TEST], "stream_engine": self.control_identities[STREAM_SOURCE],
                "input": identity(encode(INPUT))}, "REVIEW_SOURCE_AND_INPUT_SUBJECT")
        ast.parse(read_regular(self.workspace / SOURCE, MAX_JSON).decode("utf-8"), filename=SOURCE)
        require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
                and os.environ.get("GITHUB_EVENT_NAME") == "push"
                and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH
                and os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "WORKFLOW_CONTEXT")
        event = strict_json(read_regular(Path(os.environ["GITHUB_EVENT_PATH"]), MAX_JSON))
        self.head = os.environ.get("GITHUB_SHA", "")
        require(re.fullmatch("[0-9a-f]{40}", self.head)
                and event.get("created") is False
                and event.get("before") == PARENT
                and event.get("deleted") is False
                and event.get("forced") is False
                and event.get("after") == self.head
                and event.get("ref") == "refs/heads/" + BRANCH
                and event.get("repository", {}).get("full_name") == REPOSITORY, "EXPECTED_HEAD_UPDATE_CONTEXT")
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
        require(set(entries) == CONTROL_PATHS, "ISOLATED_SEVEN_FILE_TREE")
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
        check_grant(self.request)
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
        check_grant(self.request, 35)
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
            value = strict_json(data)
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
        require(self.claim is not None and self.original_zip_gets == 0 and self.delivery_gets == 0,
                "ONE_ZIP_BOUND")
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
            self.checkpoint("delivery-http.json", {"http_status": response.code, "delivery_number": 1,
                                                  "private_url_retained": False})
            require(response.code == 200, "DELIVERY_HTTP_STATUS")
            require(response.headers.get("Content-Encoding", "identity") == "identity", "DELIVERY_ENCODING")
            length = response.headers.get("Content-Length")
            require(length is None or length == str(ZIP_BYTES), "DELIVERY_DECLARED_SIZE")
            started, count = time.monotonic(), 0
            digest = hashlib.sha256()
            git = hashlib.sha1(b"blob " + str(ZIP_BYTES).encode() + b"\0")
            fd = os.open(self.raw_path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
            try:
                with os.fdopen(fd, "wb", closefd=False) as stream:
                    while True:
                        self.remaining()
                        require(time.monotonic() - started <= 600, "DELIVERY_DEADLINE")
                        chunk = response.read(min(CHUNK, ZIP_BYTES - count + 1))
                        if not chunk:
                            break
                        require(count + len(chunk) <= ZIP_BYTES, "DELIVERY_SIZE_LIMIT")
                        stream.write(chunk)
                        digest.update(chunk)
                        git.update(chunk)
                        count += len(chunk)
                    stream.flush()
                    os.fsync(fd)
            finally:
                os.close(fd)
            require(count == ZIP_BYTES and digest.hexdigest() == ZIP_SHA256, "WHOLE_ZIP_IDENTITY")
        finally:
            response.close()
        expected = {"bytes": count, "sha256": digest.hexdigest(), "git_blob": git.hexdigest()}
        require(STREAM.hash_file(self.raw_path, ZIP_BYTES, self.remaining) == expected,
                "ZIP_INDEPENDENT_STREAM_READBACK")
        self.zip_identity = expected
        self.checkpoint("original-zip-identity.json", {"status": "EXACT_ORIGINAL_BYTES",
            "artifact_id": ARTIFACT_ID, "raw_prefix_path": str(self.raw_path), **expected,
            "original_zip_request_initiations": 1, "delivery_request_initiations": 1,
            "claim_commit": self.claim, "native_acceptance_claimed": False})
        self.stage_complete_original_backup(self.raw_path)
        return self.raw_path

    def stage_complete_original_backup(self, path):
        """Preserve all exact original bytes before any member or text-export decision."""
        capability = opaque_backup_contract(INPUT)
        require(capability is not None and self.zip_identity is not None
                and self.zip_identity["bytes"] == ZIP_BYTES
                and self.zip_identity["sha256"] == ZIP_SHA256, "OPAQUE_BACKUP_COMPLETE_ORIGINAL_REQUIRED")
        destination = self.output.parent / OPAQUE_BACKUP_DIRECTORY
        require(not destination.exists() and not destination.is_symlink(), "OPAQUE_BACKUP_NOT_FRESH")
        destination.mkdir(mode=0o700)
        STREAM.copy_exact(path, destination / "original.zip", self.zip_identity, self.remaining)
        receipt = {
            "schema": "p196.native-original-zip.same-access-backup-staging.v1",
            "status": "COMPLETE_ORIGINAL_IDENTITY_VERIFIED_ARTIFACT_UPLOAD_PENDING",
            "access_classification": capability["access_classification"], "capability": capability,
            "request": identity(self.request_raw), "source_manifest": identity(self.manifest_raw),
            "source": self.control_identities[SOURCE], "stream_engine": STREAM_ENGINE_PIN,
            "original_zip": {**self.zip_identity, "filename": "original.zip", "mode": "0600"},
            "original_run_id": RUN_ID, "original_attempt": ATTEMPT, "original_artifact_id": ARTIFACT_ID,
            "original_zip_request_initiations": self.original_zip_gets,
            "delivery_request_initiations": self.delivery_gets,
            "member_validation_status": "UNVALIDATED_ORIGINAL_ARCHIVE",
            "semantic_acceptance": False, "native_acceptance_claimed": False,
            "privacy_scan_completed_by_this_copy": False, "git_export_authorized": False,
            "raw_prefix_exported": False, "original_private_delivery_url_added": False,
            "actual_artifact_upload": None}
        write_json(destination, destination / "custody.json", receipt)
        self.opaque_original_backup = {
            "status": receipt["status"], "access_classification": capability["access_classification"],
            "destination_artifact": capability["destination_artifact"], "original_zip": self.zip_identity,
            "staging_receipt": identity(encode(receipt)), "retention_days": capability["retention_days"],
            "original_expires_at": capability["original_expires_at"],
            "member_validation_status": "UNVALIDATED_ORIGINAL_ARCHIVE", "actual_artifact_upload": None}
        self.remaining()

    def scan_and_retain(self, path):
        require(OPAQUE_BACKUP is not None and self.opaque_original_backup is not None,
                "STREAM_OPAQUE_NOT_STAGED")
        original = self.output.parent / OPAQUE_BACKUP_DIRECTORY / "original.zip"
        require(STREAM.hash_file(original, ZIP_BYTES, self.remaining) == self.zip_identity,
                "STREAM_OPAQUE_WHOLE_REREAD")
        staging_raw = read_regular(original.parent / "custody.json", MAX_JSON)
        require(identity(staging_raw) == self.opaque_original_backup["staging_receipt"]
                and strict_json(staging_raw)["capability"] == OPAQUE_BACKUP, "STREAM_OPAQUE_RECEIPT")
        target = TARGETS[str(ARTIFACT_ID)]
        binary_names = OBJECT_PATHS | {"runtime/lean-4.19.0-linux.tar.zst", "runtime/default-lean4checker"}
        opened, json_bodies, observed_pins = {}, {}, {}
        json_names = {"custody.json", "project/objects.json", "runtime/asset-acquisition.json",
                      "runtime/runtime-ready.json", "publication-admission.json", "project/receipt.json"}
        def begin(index, row):
            if row["directory"]:
                return None
            name = row["canonical_path"]
            if target["kind"] == "complete" and name in binary_names:
                row["body_custody"] = "COMPLETE_UNCHANGED_ORIGINAL_ZIP_SAME_ACCESS_ONLY"
                return None
            require(row["declared_bytes"] <= MAX_REVIEW_FILE, "REVIEW_TEXT_MEMBER_LIMIT")
            self.review_text_bytes += row["declared_bytes"]
            require(self.review_text_bytes <= MAX_REVIEW_TEXT, "REVIEW_TEXT_TOTAL_LIMIT")
            temporary = self.output / "private-review-text" / ("%04d.body" % index)
            parents_under(self.output, temporary)
            fd = os.open(temporary, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
            sink = os.fdopen(fd, "wb")
            decoder = codecs.getincrementaldecoder("utf-8")("strict")
            opened[index] = (sink, decoder, temporary)
            def receive(chunk):
                decoder.decode(chunk)
                sink.write(chunk)
            return receive
        def end(index, row):
            if row["directory"]:
                return
            name = row["canonical_path"]
            observed_pins[name] = row["identity"]
            if index not in opened:
                self.completed_member_descriptors.append({"path": name, "identity": row["identity"],
                                                          "binary_in_original_zip": True})
                return
            sink, decoder, temporary = opened.pop(index)
            try:
                decoder.decode(b"", final=True)
                sink.flush()
                os.fsync(sink.fileno())
            finally:
                sink.close()
            require(STREAM.hash_file(temporary, MAX_REVIEW_FILE, self.remaining) == row["identity"],
                    "REVIEW_TEXT_WHOLE_READBACK")
            raw = read_regular(temporary, MAX_REVIEW_FILE)
            no_secrets(raw, self.token)
            parts = []
            for start in range(0, len(raw), MAX_GIT_FILE):
                piece = raw[start:start + MAX_GIT_FILE]
                name_part = "request-1/review-text/%04d/part-%04d.bin" % (index, start // MAX_GIT_FILE)
                write_new(self.retained, self.retained / name_part, piece)
                parts.append({"path": name_part, "offset": start, **identity(piece)})
            # An empty body has an explicit zero-part whole identity, never an omitted identity.
            require(sum(x["bytes"] for x in parts) == len(raw), "REVIEW_TEXT_PART_EXTENT")
            row["review_text"] = {"identity": row["identity"], "parts": parts,
                                  "encoding": "utf-8", "complete": True}
            self.completed_member_descriptors.append({"path": name, **row["review_text"]})
            if name in json_names:
                json_bodies[name] = strict_json(raw)
        try:
            result = STREAM.scan_archive(path, self.zip_identity, self.remaining, begin, end)
        finally:
            for sink, _, _ in opened.values():
                sink.close()
        self.output_join = self.join_output_inventory(target["kind"], observed_pins, json_bodies)
        result["output_inventory_join"] = self.output_join
        result["review_text_bytes"] = self.review_text_bytes
        result["binary_payloads_exported_to_Git"] = False
        result["opaque_original_staging"] = self.opaque_original_backup
        self.inventory_descriptor = split_retained(self.retained, "request-1/member-inventory-parts", encode(result))
        write_json(self.retained, self.retained / "request-1/member-inventory.json", self.inventory_descriptor)
        self.member_rows = self.completed_member_descriptors
        self.capture_passed = True

    def join_output_inventory(self, kind, pins, bodies):
        """Join identities only; a positive producer receipt is not a native acceptance decision."""
        if kind == "bootstrap":
            require(set(pins) == {"stdout.txt", "stderr.txt", "exit-code.txt", "publication-admission.json"},
                    "BOOTSTRAP_EXACT_OUTPUTS")
            admission = bodies["publication-admission.json"]
            listing = admission.get("bootstrap")
            expected = {k: v for k, v in pins.items() if k != "publication-admission.json"}
            require(isinstance(listing, dict) and listing.get("files") == expected
                    and listing.get("count") == len(expected)
                    and listing.get("bytes") == sum(x["bytes"] for x in expected.values()),
                    "BOOTSTRAP_PUBLICATION_INVENTORY")
            return {"kind": kind, "bootstrap_members_wholly_joined": True,
                    "publication_admission": pins["publication-admission.json"],
                    "cross_artifact_evidence_inventory_match": None,
                    "native_acceptance_claimed": False}
        listing = bodies["custody.json"]
        expected = {k: v for k, v in pins.items() if k != "custody.json"}
        require(listing.get("custody_file_is_self_excluded") is True
                and listing.get("files") == expected and listing.get("count") == len(expected)
                and listing.get("bytes") == sum(x["bytes"] for x in expected.values()),
                "PRODUCER_COMPLETE_CUSTODY_JOIN")
        objects = bodies["project/objects.json"]
        require(isinstance(objects, dict)
                and {"project/objects/" + k for k in objects} == set(OBJECT_PATHS),
                "EXACT_52_OBJECT_PATHS")
        for name, pin in objects.items():
            require(pins.get("project/objects/" + name) == pin, "COMPLETE_OBJECT_IDENTITY_JOIN")
        require(pins.get("runtime/default-lean4checker") == CHECKER_IDENTITY, "EXACT_DEFAULT_CHECKER")
        asset = bodies["runtime/asset-acquisition.json"]
        ready = bodies["runtime/runtime-ready.json"]
        archive = pins.get("runtime/lean-4.19.0-linux.tar.zst")
        require(archive is not None and archive["bytes"] == 343842845
                and asset.get("acquisition", {}).get("identity") == archive
                and asset.get("fresh_observed_archive") == archive
                and ready.get("official_asset") == archive,
                "WHOLE_OFFICIAL_ARCHIVE_RECEIPT_JOIN")
        project = bodies["project/receipt.json"]
        commands = project.get("commands")
        observations = project.get("axiom_observations")
        require(isinstance(commands, list) and [r.get("label") for r in commands] == COMMAND_LABELS,
                "EXACT_41_COMMAND_ROWS")
        for record in commands:
            directory = "project/commands/" + record["label"] + "/"
            require(pins.get(directory + "receipt.json") == identity(encode(record)),
                    "COMPLETE_COMMAND_RECEIPT_IDENTITY")
            require(isinstance(record.get("streams"), dict)
                    and set(record["streams"]) == {"stdout", "stderr"}, "COMMAND_STREAM_DOMAIN")
            for stream, expected_pin in record["streams"].items():
                require(pins.get(directory + stream + ".txt") == expected_pin,
                        "COMPLETE_COMMAND_STREAM_IDENTITY")
        require(isinstance(observations, list)
                and [[r.get("module"), r.get("phase")] for r in observations] == AXIOM_OBSERVATION_DOMAIN,
                "EXACT_26_AXIOM_OBSERVATION_ROWS")
        for field, filename in (("before", "source-before.json"), ("after", "source-after.json"),
                                ("runtime_before", "runtime-before.json"), ("runtime_after", "runtime-after.json"),
                                ("library_before", "library-before.json"), ("library_after", "library-after.json"),
                                ("objects", "objects.json")):
            require(project.get(field) == pins.get("project/" + filename)
                    and "project/" + filename in pins, "PROJECT_CUSTODY_POINTER_JOIN")
        require(ready.get("library_identity") == pins.get("runtime/official-library.json")
                and "runtime/official-library.json" in pins
                and ready.get("archive_catalog") == pins.get("runtime/archive-members.json")
                and "runtime/archive-members.json" in pins, "RUNTIME_CATALOG_CUSTODY_JOIN")
        return {"kind": kind, "producer_custody_members_wholly_joined": True,
                "complete_command_rows": len(commands), "complete_axiom_observation_rows": len(observations),
                "complete_native_object_identities": len(objects), "official_archive": archive,
                "default_checker": CHECKER_IDENTITY, "bootstrap_original_bytes_in_this_artifact": False,
                "other_artifact_custody": None, "native_acceptance_claimed": False}

    def finish(self):
        prefix = self.output / f"original-{ARTIFACT_ID}.zip.prefix"
        private_prefix = None
        if prefix.exists():
            pin = STREAM.hash_file(prefix, ZIP_BYTES, lambda: self.remaining(True))
            private_prefix = {"path": str(prefix), **pin,
                "mode": format(stat.S_IMODE(prefix.lstat().st_mode), "04o"),
                "status": "PRIVATE_LOCAL_PREFIX_NEVER_EXPORTED_BY_FINISH"}
        complete = self.capture_passed and self.error is None
        progress = {"status": "COMPLETE" if complete else "PARTIAL_CUSTODY_FAILURE",
                    "complete": complete, "members": self.completed_member_descriptors,
                    "native_acceptance_claimed": False}
        progress_parts = None
        if self.claim is not None and self.privacy_passed:
            progress_parts = split_retained(self.retained, "request-1/progress-parts", encode(progress))
        fixture_outputs = None
        if self.claim is not None and self.privacy_passed:
            fixture_root = Path(os.environ["RUNNER_TEMP"]) / "p196-isolated14-custody-streams"
            info = fixture_root.lstat()
            require(stat.S_ISDIR(info.st_mode) and not fixture_root.is_symlink()
                    and info.st_uid == os.getuid()
                    and all(not p.is_symlink() for p in fixture_root.parents),
                    "FIXTURE_STREAM_DIRECTORY")
            files = {}
            for name in ("fixtures.stdout", "fixtures.stderr", "fixtures.exit"):
                path = fixture_root / name
                observed = path.lstat()
                require(observed.st_uid == os.getuid() and observed.st_nlink == 1,
                        "FIXTURE_STREAM_OWNER_LINK")
                raw = read_regular(path, MAX_COMMAND)
                no_secrets(raw, self.token)
                relative = "request-1/collector-fixtures/" + name
                write_new(self.retained, self.retained / relative, raw)
                files[name] = {"path": relative, **identity(raw)}
            fixture_outputs = {
                "schema": "p196.isolated14.collector-fixture-output-custody.v1",
                "status": "COMPLETE_RAW_OUTPUTS_NOT_INDEPENDENTLY_ACCEPTED",
                "files": files, "count": 3, "complete": True,
                "fixture_source": identity(read_regular(self.workspace / TEST, MAX_JSON)),
                "collector_source": identity(read_regular(self.workspace / SOURCE, MAX_JSON)),
                "stream_engine": STREAM_ENGINE_PIN,
                "source_method_count": 27, "fixture_result_acceptance": None,
                "native_acceptance_claimed": False}
            write_json(self.retained,
                       self.retained / "request-1/collector-fixtures/custody.json", fixture_outputs)
        result = {"schema": "p196.isolated14-original-stream-custody.capture-result.v1",
            "status": "ORIGINAL_EVIDENCE_CAPTURED_NOT_INDEPENDENTLY_ACCEPTED"
                      if complete else "FAILED_CUSTODY_ATTEMPT",
            "error_code": self.error, "claim_commit": self.claim,
            "original_zip_request_initiations": self.original_zip_gets,
            "delivery_request_initiations": self.delivery_gets, "metadata_gets": self.metadata_gets,
            "maximum_original_zip_request_initiations": 1,
            "maximum_signed_delivery_initiations": 1, "automatic_retry": False,
            "original_zip_identity": self.zip_identity,
            "whole_member_inventory": self.inventory_descriptor,
            "collector_fixture_outputs": fixture_outputs,
            "completed_member_progress": progress_parts,
            "completed_member_count": len(self.completed_member_descriptors),
            "review_text_bytes": self.review_text_bytes, "output_inventory_join": self.output_join,
            "request": identity(self.request_raw), "source_manifest": identity(self.manifest_raw),
            "original_run": {"id": RUN_ID, "attempt": ATTEMPT, "job": JOB_ID,
                "controller": CONTROLLER, "expected_provider_conclusion": INPUT["run_conclusion"],
                "source_candidate": SOURCE_CANDIDATE, "source_tree": INPUT["source_tree"],
                "evidence_kind": INPUT["evidence_kind"], "input": identity(encode(INPUT))},
            "current_executor": CURRENT_EXECUTOR, "current_fence": CURRENT_FENCE,
            "native_acceptance_claimed": False, "mathematical_tools_invoked": 0,
            "job_log_endpoints_called": 0, "other_original_artifact_requests": 0,
            "claim_and_data_branch_only": BRANCH, "elapsed_seconds": time.monotonic() - self.started,
            "git_publication_status": "PENDING_SEPARATE_REAL_OS_RESULT",
            "privacy_passed": self.privacy_passed, "review_text_export_complete": complete,
            "raw_binary_exported_to_Git": False, "whole_ZIP_privacy_scan_claimed": False,
            "private_original_prefix": private_prefix,
            "opaque_original_artifact_backup": self.opaque_original_backup,
            "same_access_backup_actual_upload": None}
        self.checkpoint("capture-result.json", result)
        if self.claim is not None and self.privacy_passed:
            self.check_sources()
            write_json(self.retained, self.retained / "request-1/capture-result.json", result)
            write_new(self.retained, self.retained / "request-1/request.json", self.request_raw)
            write_new(self.retained, self.retained / "request-1/source-manifest.json", self.manifest_raw)
            write_json(self.retained, self.retained / "request-1/prepublication-command-ledger.json",
                       {"commands": self.command_records, "later_publication_commands_in_backup": True})
            count = 0
            with os.scandir(self.output / "commands") as commands:
                for entry in commands:
                    count += 1
                    require(count <= 128 and re.fullmatch(r"[0-9]{3}\.(stdout|stderr)", entry.name)
                            and entry.is_file(follow_symlinks=False), "COMMAND_CUSTODY_SCOPE")
                    data = read_regular(self.output / "commands" / entry.name, MAX_COMMAND)
                    no_secrets(data, self.token)
                    write_new(self.retained, self.retained / "request-1/commands" / entry.name, data)
            public_inventory(self.retained, self.token)
            self.final_commit = self.publish_commit(self.claim,
                "Retain complete streamed member identities and review text; original ZIP stays same-access",
                final=True)
        self.checkpoint("git-delivery.json", {"claim_commit": self.claim,
            "final_commit": self.final_commit, "git_push_attempts": self.git_push_attempts,
            "native_acceptance_claimed": False,
            "status": "REMOTE_EXACT_COMMIT_READBACK" if self.final_commit else "NO_DATA_COMMIT"})
        self.checkpoint("complete-command-ledger.json", {"commands": self.command_records})
        print("final_custody_commit=" + (self.final_commit or "NONE"), flush=True)
        return 0 if complete and self.final_commit else 1

def safe_error(error):
    if (isinstance(error, Stop) or (STREAM is not None and isinstance(error, STREAM.Rejected))) and re.fullmatch("[A-Z0-9_]+", str(error)):
        return str(error)
    return type(error).__name__

def signal_stop(number, frame):
    raise Stop("SIGNAL_" + str(number))

def describe_opaque_backup():
    """Recheck the exact separate two-file staging area; emit no original bytes."""
    workspace = Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True)
    runner = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    request_raw = read_regular(workspace / REQUEST, MAX_JSON)
    request = strict_json(request_raw)
    load_stream_engine(workspace)
    bind_input(request)
    check_grant(request, 20 * 60)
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
    receipt = strict_json(receipt_raw)
    pin = STREAM.hash_file(destination / "original.zip", ZIP_BYTES, lambda: None)
    require(pin["bytes"] == ZIP_BYTES and pin["sha256"] == ZIP_SHA256
            and receipt.get("original_zip") == {**pin, "filename": "original.zip", "mode": "0600"},
            "OPAQUE_BACKUP_WHOLE_IDENTITY")
    require(receipt.get("schema") == "p196.native-original-zip.same-access-backup-staging.v1"
            and receipt.get("status") == "COMPLETE_ORIGINAL_IDENTITY_VERIFIED_ARTIFACT_UPLOAD_PENDING"
            and receipt.get("capability") == OPAQUE_BACKUP
            and receipt.get("request") == identity(request_raw)
            and receipt.get("source_manifest") == identity(read_regular(workspace / MANIFEST, MAX_JSON))
            and receipt.get("source") == identity(read_regular(workspace / SOURCE, MAX_JSON))
            and receipt.get("stream_engine") == STREAM_ENGINE_PIN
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
    require(STREAM.hash_file(destination / "original.zip", ZIP_BYTES, lambda: None) == pin
            and read_regular(destination / "custody.json", MAX_JSON) == receipt_raw,
            "OPAQUE_BACKUP_FINAL_REREAD")
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="ascii") as output:
        output.write("ready=true\nartifact_name=" + capability["destination_artifact"]
                     + "\nretention_days=" + str(capability["retention_days"]) + "\n")
    print("opaque_original_backup=" + json.dumps({
        "status": "COMPLETE_ORIGINAL_IDENTITY_VERIFIED_ARTIFACT_UPLOAD_PENDING",
        "destination_artifact": capability["destination_artifact"],
        "original_zip": pin, "custody_receipt": identity(receipt_raw),
        "member_validation_status": "UNVALIDATED_ORIGINAL_ARCHIVE",
        "actual_artifact_upload": None}, sort_keys=True), flush=True)
    return 0

def backup_only():
    """A separate bounded metadata backup; never copy a private prefix or binary payload."""
    workspace = Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True)
    runner = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    load_stream_engine(workspace)
    request_raw = read_regular(workspace / REQUEST, MAX_JSON)
    request = strict_json(request_raw)
    bind_input(request)
    source = runner / "p196-original-evidence-custody"
    destination = runner / "p196-isolated14-custody-metadata-backup"
    require(not destination.exists() and not destination.is_symlink(), "BACKUP_NOT_FRESH")
    destination.mkdir(mode=0o700)
    token = os.environ.get("GITHUB_TOKEN", "")
    rows, total = [], 0
    def add(path, name):
        nonlocal total
        path = STREAM.no_symlink(path)
        pin = STREAM.hash_file(path, MAX_GIT_FILE, lambda: None)
        data = read_regular(path, MAX_GIT_FILE)
        require(identity(data) == pin, "BACKUP_INPUT_CHANGED")
        no_secrets(data, token)
        total += pin["bytes"]
        require(len(rows) < MAX_GIT_FILES and total <= MAX_GIT_BYTES, "BACKUP_COMPLETE_BOUND")
        rows.append({"source": path, "name": name, "identity": pin})
    for relative in sorted(CONTROL_PATHS):
        add(workspace / relative, "controls/" + relative)
    retained = workspace / "retained"
    if retained.exists():
        listing = public_inventory(retained, token)
        for row in listing["files"]:
            add(retained / row["path"], "retained/" + row["path"])
    if source.exists():
        require(source.is_dir() and not source.is_symlink(), "BACKUP_WORK_DIRECTORY")
        for entry in sorted(source.iterdir()):
            if entry.name.endswith(".json"):
                add(entry, "execution/" + entry.name)
        commands = source / "commands"
        if commands.exists():
            count = 0
            for entry in sorted(commands.iterdir()):
                count += 1
                require(count <= 128 and re.fullmatch(r"[0-9]{3}\.(stdout|stderr)", entry.name),
                        "BACKUP_COMMAND_NAME")
                add(entry, "execution/commands/" + entry.name)
    archive_path = destination / "metadata.zip"
    with zipfile.ZipFile(archive_path, "x", compression=zipfile.ZIP_STORED, allowZip64=True) as archive:
        for row in rows:
            with STREAM.FrozenFile(row["source"], MAX_GIT_FILE) as opened:
                with archive.open(row["name"], "w", force_zip64=True) as sink:
                    pin, _ = STREAM.digest_stream(opened.stream, row["identity"]["bytes"], lambda: None, sink.write)
                require(pin == row["identity"], "BACKUP_ARCHIVE_INPUT_IDENTITY")
    archive_pin = STREAM.hash_file(archive_path, MAX_ARCHIVE, lambda: None)
    receipt = {"schema": "p196.isolated14.metadata-backup.v1", "files": [
        {"path": r["name"], **r["identity"]} for r in rows],
        "count": len(rows), "expanded_bytes": total, "archive": archive_pin,
        "original_ZIP_bytes_in_this_backup": False, "private_prefix_exported": False,
        "raw_binary_exported": False, "native_acceptance_claimed": False}
    write_json(destination, destination / "custody.json", receipt)
    print(json.dumps({"status": "COMPLETE_BOUNDED_METADATA_BACKUP", "archive": archive_pin,
                      "native_acceptance_claimed": False}, sort_keys=True))
    return 0

def main():
    resource_limits()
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
        path = collector.download_original()
        collector.scan_and_retain(path)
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
