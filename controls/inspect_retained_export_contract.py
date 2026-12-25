#!/usr/bin/env python3
"""Inspect one pinned review-carrier failure artifact; never execute its contents."""
from __future__ import annotations

import base64
import datetime as dt
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import signal
import shutil
import stat
import tarfile
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
import zlib

REPOSITORY = "taco-jpg/p196-algorithm"
REPOSITORY_ID = 1417407400
RUN = 51784340129
ATTEMPT = 1
JOB = 160090867284
CONTROL = "91fbf45d8e46aef4e5ed9ddd9d9ed15abbc46210"
CONTROL_TREE = "8555779df7a2ec24659863acb59ca5c0d1d70170"
ORIGINAL_BRANCH = "maintenance/subject-migration-final-continuation-20261225"
INSPECTION_BRANCH = "maintenance/subject-migration-source-failure-inspection-20261225"
ARTIFACT = 17847969359
ARTIFACT_NAME = "p196-source-preparation-51784340129-1"
ZIP_BYTES = 1805310559
ZIP_SHA256 = "40f90a45163729af60a8e5768d228fdac049f1979b90092cfd325ab416d727bc"
API = "https://api.github.com/repos/" + REPOSITORY
EVIDENCE_NAME = "source-failure-inspection-51784340129-1"
MAX_API_BYTES = 1024 * 1024
MAX_WIRE_BYTES = ZIP_BYTES + 8 * 1024 * 1024
MAX_FILE_BYTES = 160 * 1024 * 1024
MAX_EXPANDED_BYTES = 2 * 1024**3
MIN_FREE_BYTES = 8 * 1024**3
LARGE_MEMBER = "checkpoint/source-preparation-workspace.tar.gz"
LARGE_MEMBER_PIN = {
    "bytes": 1638528184,
    "sha256": "eef6621a81805b188078a4c2dd87774f56f393ac070d0cd237c605909c5ab891",
    "git_blob": "542f079ea4e2f24d09591ed96050313f2feed8c0",
}
WORKSPACE_MANIFEST_MEMBER = "checkpoint/workspace-members.json"
WORKSPACE_EXPORT_MEMBER = "checkpoint/receipt.json"
WORKSPACE_SELECTED = (
    "operational_custody6_preparation/caller/receipt.json",
    "operational_custody6_preparation/component/preparation-receipt.json",
    "continuation_preparation_01/materialization/materialization-receipt.json",
)
MAX_SELECTED_WORKSPACE_BYTES = 160 * 1024
MAX_WORKSPACE_MEMBERS = 26438
MAX_WORKSPACE_EXPANDED_BYTES = 10 * 1024**3
MAX_ENTRIES = 20008
MAX_FILES = 10003
MAX_SELECTED_FILE_BYTES = 2 * 1024 * 1024
MAX_SELECTED_BYTES = 3 * 1024 * 1024
MAX_STDOUT_BYTES = 6 * 1024 * 1024
MAX_TERMINAL_RECEIPT_BYTES = 512 * 1024
MAX_TERMINAL_STDOUT_BYTES = 1024 * 1024
FRAME_BYTES = 12 * 1024
DEADLINE_SECONDS = 900
HTTP_SECONDS = 30
SAFE_NAME = re.compile(r"[A-Za-z0-9_.][A-Za-z0-9._/-]{0,1023}\Z")
SECRET_TEXT = re.compile(
    rb"(?:\bgh[pousr]_[A-Za-z0-9]{20,}|\bgithub_pat_[A-Za-z0-9_]{20,}"
    rb"|\b(?:authorization|proxy-authorization)\s*:\s*(?:bearer|token)\s+\S+"
    rb"|https?://[^\s\"<>]*[?&](?:sig|signature|x-amz-signature|x-goog-signature|access_token|token)=)",
    re.I,
)
# Logical paths follow exact91fb workflow, d025 failure retention and b615 custody.
# Selected bodies stay original; complete ZIP and all outer members remain retained.
EXTERNAL_ROOT = "/workspace/library-files/.p196-continuation104"
RETAINED_PREFIX = "external-evidence/files/"
SELECTED_MEMBERS = {
    "context.json": "original-workflow-context",
    "workflow-outcomes.json": "original-workflow-outcomes",
    "external-evidence/manifest.json": "original-external-retention-manifest",
    "checkpoint/receipt.json": "original-current-workspace-export-receipt",
    "review-phase-forwarder.log": "original-review-phase-forwarder-log",
}
for _relative, _role in (
    ("phases/actual-source-component-review-carrier.json", "original-failed-review-phase"),
    ("phases/actual-source-component-review-carrier.log", "original-failed-review-log"),
    ("caller_requests/review/request.json", "original-review-request"),
    ("caller_requests/review/receipt.json", "original-review-request-binding-receipt"),
    ("review_carrier/failure.json", "original-carrier-failure-if-present"),
    ("review_carrier/receipt.json", "original-carrier-terminal-if-present"),
    ("review_carrier/receipt.prepared.json", "original-carrier-prepared-if-present"),
    ("restoration/restoration-receipt.json", "original-successful-restoration-receipt"),
    ("restoration/request.json", "original-restoration-request"),
    ("retained_source_recovery/receipt.json", "original-current-recovery-receipt"),
    ("retained_source_wrapper_intake/receipt.json", "original-current-wrapper-intake-receipt"),
    ("caller_requests/recovery/request.json", "original-recovery-request"),
    ("caller_requests/recovery/receipt.json", "original-recovery-binding-receipt"),
    ("caller_requests/operational6/request.json", "original-operational6-request"),
    ("caller_requests/operational6/receipt.json", "original-operational6-binding-receipt"),
    ("caller_requests/history/request.json", "original-history-request"),
    ("caller_requests/history/receipt.json", "original-history-binding-receipt"),
    ("current_history_hydration_01/current-history-hydration-receipt.json", "original-current-history-receipt"),
    ("workspace_restoration_bindings/binding-receipt.json", "original-preserved-binding-receipt"),
    ("workspace_restoration_bindings/restorer-request.json", "original-preserved-restorer-request"),
    ("workspace_restoration_bindings/derived-provider-custody.json", "original-preserved-provider-custody"),
):
    SELECTED_MEMBERS[RETAINED_PREFIX + _relative] = _role
OPTIONAL_MEMBERS = {
    RETAINED_PREFIX + "review_carrier/failure.json",
    RETAINED_PREFIX + "review_carrier/receipt.json",
    RETAINED_PREFIX + "review_carrier/receipt.prepared.json",
}
OMITTED_DUPLICATES = [
    "intake/source-workspace/members",
    "intake/source-workspace/original-artifact.zip",
    "intake/source-workspace/original-artifact.zip.partial",
    "retained_source_wrapper_intake/retained-source-workspace-wrapper/original-artifact.zip",
    "retained_source_wrapper_intake/retained-source-workspace-wrapper/original-artifact.zip.partial",
    "retained_source_wrapper_intake/retained-source-workspace-wrapper/members",
    "retained_source_recovery/extraction/members",
    "retained_source_recovery/legacy/intake/source-workspace/members",
]

class InspectionFailure(Exception):
    pass


def need(condition, code):
    if not condition:
        raise InspectionFailure(code)


def same(value, expected, code):
    need(type(value) is type(expected) and value == expected, code)


def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def identity(raw):
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest(),
    }


def json_bytes(value):
    return (json.dumps(value, ensure_ascii=True, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()


def unique(pairs):
    value = {}
    for key, item in pairs:
        need(key not in value, "duplicate-json-key")
        value[key] = item
    return value


def invalid_constant(_):
    raise InspectionFailure("nonfinite-json")


def object_json(raw):
    value = json.loads(raw.decode("utf-8"), object_pairs_hook=unique, parse_constant=invalid_constant)
    need(type(value) is dict, "json-object-required")
    return value


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class Inspector:
    def __init__(self, root, token):
        self.root = root
        self.token = token
        self.start = time.monotonic()
        self.deadline = self.start + DEADLINE_SECONDS
        self.wire_bytes = 0
        self.stdout_bytes = 0
        self.network = []
        self.files = []
        self.zip_download = None
        self.member_copy_in_progress = None
        self.opener = urllib.request.build_opener(
            urllib.request.ProxyHandler({}), NoRedirect()
        )

    def remaining(self):
        left = self.deadline - time.monotonic()
        need(left > 0, "overall-deadline")
        return left

    def put(self, relative, raw):
        path = self.root / relative
        path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        for parent in (path.parent, *path.parent.parents):
            if parent == self.root.parent:
                break
            need(parent.is_dir() and not parent.is_symlink(), "evidence-parent-type")
        fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        with os.fdopen(fd, "wb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
        same(path.read_bytes(), raw, "evidence-readback")
        return identity(raw)

    def file_identity(self, path, cap):
        self.remaining()
        need(path.is_absolute() and path.resolve(strict=True) == path
             and path.is_relative_to(self.root), "retained-file-path")
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
        try:
            before = os.fstat(fd)
            need(stat.S_ISREG(before.st_mode) and 0 <= before.st_size <= cap,
                 "retained-file-shape")
            sha256 = hashlib.sha256()
            git_blob = hashlib.sha1(b"blob " + str(before.st_size).encode("ascii") + b"\0")
            count, crc = 0, 0
            with os.fdopen(fd, "rb", closefd=False) as stream:
                while True:
                    self.remaining()
                    chunk = stream.read(1024 * 1024)
                    if not chunk:
                        break
                    count += len(chunk)
                    need(count <= before.st_size and count <= cap, "retained-file-byte-bound")
                    sha256.update(chunk)
                    git_blob.update(chunk)
                    crc = zlib.crc32(chunk, crc)
            after = os.fstat(fd)
            current = path.lstat()
            fields = ("st_dev", "st_ino", "st_mode", "st_size", "st_mtime_ns", "st_ctime_ns")
            need(all(getattr(before, key) == getattr(after, key) == getattr(current, key)
                     for key in fields) and count == before.st_size, "retained-file-changed")
            return {"bytes":count,"sha256":sha256.hexdigest(),"git_blob":git_blob.hexdigest()}, crc & 0xffffffff
        finally:
            os.close(fd)

    def response_file(self, response, path, cap):
        same(path, self.root / "original-artifact.zip.partial", "download-partial-path")
        same(cap, ZIP_BYTES, "download-original-byte-bound")
        length = response.headers.get("Content-Length")
        if length is not None:
            need(re.fullmatch(r"[0-9]+", length) is not None and int(length) <= cap,
                 "http-content-length")
        self.zip_download = {
            "path":"original-artifact.zip.partial","expected_bytes":ZIP_BYTES,
            "expected_sha256":ZIP_SHA256,"network_bytes_observed":0,
            "complete_readback_verified":False,"published":False}
        fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        sha256, count = hashlib.sha256(), 0
        with os.fdopen(fd, "wb") as stream:
            while True:
                self.remaining()
                chunk = response.read(min(65536, cap + 1 - count))
                if not chunk:
                    break
                count += len(chunk)
                self.wire_bytes += len(chunk)
                self.zip_download["network_bytes_observed"] = count
                need(count <= cap and self.wire_bytes <= MAX_WIRE_BYTES, "http-byte-limit")
                same(stream.write(chunk), len(chunk), "download-short-write")
                sha256.update(chunk)
            stream.flush()
            os.fsync(stream.fileno())
        if length is not None:
            same(count, int(length), "http-short-response")
        observed, _crc = self.file_identity(path, cap)
        same(observed["bytes"], count, "download-readback-length")
        same(observed["sha256"], sha256.hexdigest(), "download-readback-sha256")
        self.zip_download.update(complete_readback_verified=True, observed=observed)
        return observed

    def response_bytes(self, response, cap):
        length = response.headers.get("Content-Length")
        if length is not None:
            need(re.fullmatch(r"[0-9]+", length) is not None and int(length) <= cap,
                 "http-content-length")
        chunks, total = [], 0
        while True:
            self.remaining()
            chunk = response.read(min(65536, cap + 1 - total))
            if not chunk:
                break
            total += len(chunk)
            self.wire_bytes += len(chunk)
            need(total <= cap and self.wire_bytes <= MAX_WIRE_BYTES, "http-byte-limit")
            chunks.append(chunk)
        if length is not None:
            same(total, int(length), "http-short-response")
        return b"".join(chunks)

    def request(self, label, url, cap, *, authenticated, redirect=False, streamed_path=None):
        self.remaining()
        if authenticated:
            need(url.startswith(API + "/"), "authenticated-api-boundary")
        else:
            parsed = urllib.parse.urlsplit(url)
            need(parsed.scheme == "https" and parsed.hostname is not None
                 and parsed.hostname.endswith(".blob.core.windows.net")
                 and parsed.username is None and parsed.password is None
                 and parsed.port in (None, 443) and not parsed.fragment,
                 "signed-download-host")
        headers = {"User-Agent": "p196-original-source-failure-artifact-inspector",
                   "Accept-Encoding": "identity"}
        if authenticated:
            headers.update({
                "Authorization": "Bearer " + self.token,
                "Accept": "application/vnd.github+json",
                "X-GitHub-Api-Version": "2022-11-28",
            })
        request = urllib.request.Request(url, headers=headers, method="GET")
        record = {"label": label, "authenticated_github_api": authenticated,
                  "started_at": now(), "status": "started"}
        self.network.append(record)
        response = None
        try:
            try:
                response = self.opener.open(request, timeout=min(HTTP_SECONDS, self.remaining()))
            except urllib.error.HTTPError as error:
                response = error
            record["http_status"] = response.code
            if redirect:
                same(response.code, 302, "artifact-redirect-status")
                location = response.headers.get("Location")
                need(type(location) is str and len(location) <= 16384, "artifact-redirect-location")
                record["status"] = "redirect-received-url-not-retained"
                return location
            same(response.code, 200, "http-status")
            if streamed_path is not None:
                need(not authenticated and not redirect and cap == ZIP_BYTES,
                     "streamed-download-scope")
                observed = self.response_file(response, streamed_path, cap)
                record.update(status="received", body=observed, streamed=True)
                return observed
            raw = self.response_bytes(response, cap)
            record.update(status="received", body=identity(raw))
            return raw
        except BaseException as error:
            record.update(status="failed", error_type=type(error).__name__)
            raise
        finally:
            if response is not None:
                response.close()
            record["finished_at"] = now()

    def api_json(self, label, tail):
        raw = self.request(label, API + tail, MAX_API_BYTES, authenticated=True)
        self.put("provider/" + label + ".json", raw)
        return object_json(raw)

    def provider_bindings(self):
        run = self.api_json("original-attempt", "/actions/runs/%d/attempts/%d" % (RUN, ATTEMPT))
        for key, value in (
            ("id", RUN), ("run_attempt", ATTEMPT), ("head_sha", CONTROL),
            ("head_branch", ORIGINAL_BRANCH), ("status", "completed"), ("conclusion", "failure"),
            ("event", "push"), ("name", "Resume and review the mathematical migration"),
            ("path", ".github/workflows/source-preparation.yml"), ("workflow_id", 467857149),
        ):
            same(run[key], value, "original-run-" + key)
        for key in ("repository", "head_repository"):
            same(run[key]["id"], REPOSITORY_ID, "original-repository-id")
            same(run[key]["full_name"], REPOSITORY, "original-repository-name")
        jobs = self.api_json("original-attempt-jobs",
                             "/actions/runs/%d/attempts/%d/jobs?per_page=100" % (RUN, ATTEMPT))
        same(jobs["total_count"], 1, "original-job-count")
        need(type(jobs["jobs"]) is list and len(jobs["jobs"]) == 1, "original-jobs-list")
        job = jobs["jobs"][0]
        for key, value in (
            ("id", JOB), ("run_id", RUN), ("run_attempt", ATTEMPT), ("name", "final_prepare"),
            ("head_sha", CONTROL), ("head_branch", ORIGINAL_BRANCH),
            ("status", "completed"), ("conclusion", "failure"),
        ):
            same(job[key], value, "original-job-" + key)
        steps = job["steps"]
        need(type(steps) is list and len({step["name"] for step in steps}) == len(steps),
             "original-job-step-names")
        for name, expected in (
            ("Initialize the external restoration namespace", "success"),
            ("Check out the exact reviewed source controls", "success"),
            ("Verify and materialize the complete pinned controls", "success"),
            ("Bind the retained source wrapper to this controller", "success"),
            ("Acquire the preserved original source wrapper", "success"),
            ("Recover the retained original source inputs", "success"),
            ("Restore the actual Git index and prepared source components", "success"),
            ("Prepare the six preserved operational evidence files", "success"),
            ("Verify and hydrate the exact current historical source closures", "success"),
            ("Expose the actual prepared files for independent review", "failure"),
            ("Retain the actual workspace and every completed preparation", "success"),
            ("Preserve all observed external continuation evidence", "success"),
            ("Retain the downloaded source wrapper or partial download", "success"),
            ("Preserve the actual restoration workflow outcomes", "success"),
            ("Upload the complete source restoration checkpoint", "success"),
        ):
            matches = [step for step in steps if step["name"] == name]
            need(len(matches) == 1, "original-job-step-missing")
            same(matches[0]["status"], "completed", "original-job-step-status")
            same(matches[0]["conclusion"], expected, "original-job-step-conclusion")
        commit = self.api_json("original-controller", "/git/commits/" + CONTROL)
        same(commit["sha"], CONTROL, "original-controller-commit")
        same(commit["tree"]["sha"], CONTROL_TREE, "original-controller-tree")
        artifact = self.api_json("original-artifact", "/actions/artifacts/%d" % ARTIFACT)
        for key, value in (
            ("id", ARTIFACT), ("name", ARTIFACT_NAME), ("size_in_bytes", ZIP_BYTES),
            ("digest", "sha256:" + ZIP_SHA256), ("expired", False),
            ("url", API + "/actions/artifacts/%d" % ARTIFACT),
            ("archive_download_url", API + "/actions/artifacts/%d/zip" % ARTIFACT),
            ("created_at", "2026-12-25T12:26:25Z"),
        ):
            same(artifact[key], value, "original-artifact-" + key)
        for key, value in (
            ("id", RUN), ("repository_id", REPOSITORY_ID), ("head_repository_id", REPOSITORY_ID),
            ("head_sha", CONTROL), ("head_branch", ORIGINAL_BRANCH),
        ):
            same(artifact["workflow_run"][key], value, "artifact-run-" + key)
        return {"run": RUN, "attempt": ATTEMPT, "job": JOB, "control_commit": CONTROL,
                "control_tree": CONTROL_TREE, "original_conclusion": "failure",
                "artifact_id": ARTIFACT, "artifact_name": ARTIFACT_NAME,
                "commit_tree_scope": "Authenticated provider commit-to-tree observation."}

    def acquire_zip(self):
        signed = self.request("artifact-download-redirect",
                              API + "/actions/artifacts/%d/zip" % ARTIFACT,
                              0, authenticated=True, redirect=True)
        partial = self.root / "original-artifact.zip.partial"
        final = self.root / "original-artifact.zip"
        try:
            observed = self.request("artifact-signed-download", signed, ZIP_BYTES,
                                    authenticated=False, streamed_path=partial)
        finally:
            signed = None
        same(observed["bytes"], ZIP_BYTES, "original-zip-length")
        same(observed["sha256"], ZIP_SHA256, "original-zip-sha256")
        need(not os.path.lexists(final), "original-zip-final-already-exists")
        owned = partial.lstat()
        need(stat.S_ISREG(owned.st_mode), "original-zip-partial-type")
        os.link(partial, final, follow_symlinks=False)
        linked = final.lstat()
        need((linked.st_dev, linked.st_ino) == (owned.st_dev, owned.st_ino),
             "original-zip-exclusive-publication")
        self.zip_download.update(published=True, path="original-artifact.zip")
        current = partial.lstat()
        need((current.st_dev, current.st_ino) == (owned.st_dev, owned.st_ino),
             "original-zip-owned-partial-changed")
        partial.unlink()
        directory = os.open(self.root, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        try:
            os.fsync(directory)
        finally:
            os.close(directory)
        return final

    def inspect_zip(self, path):
        with zipfile.ZipFile(path, "r") as archive:
            entries = archive.infolist()
            need(3 <= len(entries) <= MAX_ENTRIES, "zip-entry-count")
            names, folded, kinds, regular, directories, expanded = set(), set(), {}, [], [], 0
            for item in entries:
                self.remaining()
                name = item.filename
                same(item.orig_filename, name, "zip-filename-normalization")
                need(SAFE_NAME.fullmatch(name) is not None and "\\" not in name
                     and all(part not in ("", ".", "..") for part in name.rstrip("/").split("/"))
                     and not PurePosixPath(name).is_absolute(), "zip-path")
                key = name.rstrip("/")
                need(key not in names and key.casefold() not in folded, "zip-duplicate-path")
                names.add(key)
                folded.add(key.casefold())
                need(not item.flag_bits & 1 and item.compress_type in
                     (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED), "zip-encryption-or-compression")
                mode = item.external_attr >> 16
                kind = stat.S_IFMT(mode)
                need(item.create_system in (0, 3), "zip-origin-system")
                kinds[key] = item.is_dir()
                if item.is_dir():
                    need(kind in (0, stat.S_IFDIR) and item.file_size == 0 and item.CRC == 0,
                         "zip-directory")
                    same(archive.read(item), b"", "zip-directory-body")
                    directories.append({"path": name, "zip_mode": mode,
                                        "crc32": "00000000", "bytes": 0})
                    continue
                need(kind in (0, stat.S_IFREG), "zip-special-file")
                maximum = LARGE_MEMBER_PIN["bytes"] if name == LARGE_MEMBER else MAX_FILE_BYTES
                need(0 <= item.file_size <= maximum and item.compress_size <= ZIP_BYTES,
                     "zip-file-size")
                if name == LARGE_MEMBER:
                    same(item.file_size, LARGE_MEMBER_PIN["bytes"], "checkpoint-member-length")
                expanded += item.file_size
                need(expanded <= MAX_EXPANDED_BYTES, "zip-expanded-limit")
                regular.append(item)
            need(3 <= len(regular) <= MAX_FILES, "zip-regular-file-count")
            for name in kinds:
                for parent in PurePosixPath(name).parents:
                    if str(parent) != ".":
                        need(kinds.get(str(parent), True), "zip-file-parent-conflict")
            need(sum(item.filename == LARGE_MEMBER for item in regular) == 1,
                 "exact-checkpoint-member-required")
            for item in sorted(regular, key=lambda entry: entry.filename):
                self.remaining()
                maximum = LARGE_MEMBER_PIN["bytes"] if item.filename == LARGE_MEMBER else MAX_FILE_BYTES
                path = self.root / "original-files" / item.filename
                path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
                for parent in (path.parent, *path.parent.parents):
                    if parent == self.root.parent:
                        break
                    need(parent.is_dir() and not parent.is_symlink(), "evidence-parent-type")
                size, crc = 0, 0
                sha256 = hashlib.sha256()
                git_blob = hashlib.sha1(b"blob " + str(item.file_size).encode("ascii") + b"\0")
                self.member_copy_in_progress = {"path":item.filename,
                                               "expected_bytes":item.file_size,
                                               "copied_bytes":0,"verified":False}
                fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
                with os.fdopen(fd, "wb") as output:
                    with archive.open(item, "r") as stream:
                        while True:
                            self.remaining()
                            chunk = stream.read(65536)
                            if not chunk:
                                break
                            size += len(chunk)
                            need(size <= item.file_size and size <= maximum, "zip-expanded-file")
                            same(output.write(chunk), len(chunk), "zip-custody-short-write")
                            self.member_copy_in_progress["copied_bytes"] = size
                            crc = zlib.crc32(chunk, crc)
                            sha256.update(chunk)
                            git_blob.update(chunk)
                    output.flush()
                    os.fsync(output.fileno())
                same(size, item.file_size, "zip-member-length")
                same(crc & 0xffffffff, item.CRC, "zip-member-crc")
                expected = {"bytes":size,"sha256":sha256.hexdigest(),"git_blob":git_blob.hexdigest()}
                info, readback_crc = self.file_identity(path, maximum)
                same(info, expected, "zip-member-complete-readback")
                same(readback_crc, item.CRC, "zip-member-readback-crc")
                if item.filename == LARGE_MEMBER:
                    same(info, LARGE_MEMBER_PIN, "exact-checkpoint-member-identity")
                info.update(path=item.filename, crc32="%08x" % item.CRC,
                            compressed_bytes=item.compress_size, zip_mode=item.external_attr >> 16,
                            compression=item.compress_type, create_system=item.create_system)
                self.files.append(info)
                self.member_copy_in_progress = None
            same(sum(item["bytes"] for item in self.files), expanded, "zip-expanded-accounting")
        self.put("original-files-manifest.json", json_bytes({
            "schema": "p196.original-restoration-failure-artifact-members.v1",
            "artifact_id": ARTIFACT, "zip_bytes": ZIP_BYTES, "zip_sha256": ZIP_SHA256,
            "regular_files": self.files, "regular_file_count": len(self.files),
            "directories": directories, "expanded_bytes": expanded,
            "extraction_mode": "Owned custody copies are mode 0600; original ZIP metadata is retained.",
            "native_acceptance": "NOT_CLAIMED",
        }))

    def member(self, name):
        need(name != LARGE_MEMBER, "large-checkpoint-must-remain-streamed")
        path = self.root / "original-files" / name
        need(path.is_file() and not path.is_symlink()
             and path.stat().st_size <= MAX_FILE_BYTES, "bounded-original-member-read")
        return path.read_bytes()

    def original_context(self):
        context = object_json(self.member("context.json"))
        outcomes = object_json(self.member("workflow-outcomes.json"))
        same(context["schema"], "p196.source-restoration.workflow-context.v1", "original-context-schema")
        same(outcomes["schema"], "p196.retained-source-restoration.workflow-outcomes.v1", "original-outcomes-schema")
        for value in (context, outcomes):
            for key, expected in (
                ("controller_commit", CONTROL), ("run_id", str(RUN)),
                ("run_attempt", str(ATTEMPT)), ("source_only", True),
                ("canonical_applications", 0), ("native_verification", "not-run"),
                ("main_updated", False),
            ):
                same(value[key], expected, "original-context-" + key)
        for key, expected in (
            ("repository", REPOSITORY), ("ref", "refs/heads/" + ORIGINAL_BRANCH),
            ("job", "final_prepare"), ("event", "push"),
        ):
            same(context[key], expected, "original-initialization-" + key)
        same(outcomes["final_acceptance"], False, "original-final-acceptance")
        expected_steps = {name: "success" for name in (
            "INITIALIZE", "CHECKOUT", "BOOTSTRAP", "INTAKE_BINDING", "INTAKE",
            "RETAINED_RECOVERY", "RESTORATION", "OPERATIONAL6", "HISTORY",
            "WORKSPACE_EXPORT", "EXTERNAL_EVIDENCE", "ORIGINAL_INTAKE_RETENTION")}
        expected_steps["REVIEW_CARRIER"] = "failure"
        same(outcomes["steps"], expected_steps, "original-retained-source-step-outcomes")
        for key, expected in (
            ("retained_original_inputs_recovered", True),
            ("workspace_restoration_step_succeeded", True),
            ("operational6_preparation_step_succeeded", True),
            ("history_closure_step_succeeded", True),
            ("actual_review_carrier_step_succeeded", False),
            ("original_source_178420_reacquired", False),
            ("original_79673_reexecuted", False),
            ("retained_wrapper_artifact_id", 17845045214),
            ("original_failure_preserved", True),
        ):
            same(outcomes[key], expected, "original-retained-source-" + key)
        same(outcomes["original_preparers_reexecuted"], 0, "original-preparer-execution-count")
        same(outcomes["actual_independent_component_acceptance"], None, "original-component-acceptance")
        same(outcomes["P196"], "UNRESOLVED", "original-problem-status")

        retained = object_json(self.member("external-evidence/manifest.json"))
        for key, expected in (
            ("schema", "p196.source-restoration.external-evidence-retention.v1"),
            ("status", "COMPLETE_OBSERVED_EXTERNAL_EVIDENCE_COPIED_NOT_ACCEPTED"),
            ("executed", True), ("external_root_present", True),
            ("controller_commit", CONTROL), ("run_id", str(RUN)),
            ("run_attempt", str(ATTEMPT)), ("source_root", EXTERNAL_ROOT),
            ("omitted_duplicate_paths", OMITTED_DUPLICATES),
            ("source_files_changed", False), ("canonical_writes", 0), ("native_runs", 0),
            ("artifact_acquisitions", 0), ("remote_ref_writes", 0), ("main_publication", None),
        ):
            same(retained[key], expected, "original-retention-" + key)
        rows = retained["files"]
        need(type(rows) is list and len(rows) <= 10000, "original-retention-file-list")
        indexed = {item["path"]: item for item in self.files}
        observed, total, logical_modes = set(), 0, {}
        for row in rows:
            self.remaining()
            need(type(row) is dict and type(row.get("source")) is dict
                 and type(row.get("retained")) is dict, "original-retention-row")
            src, dst = row["source"], row["retained"]
            relative = src["relative_path"]
            need(type(relative) is str and SAFE_NAME.fullmatch(relative) is not None
                 and all(part not in ("", ".", "..") for part in relative.split("/"))
                 and not relative.startswith("/") and not relative.endswith("/"),
                 "original-retention-relative-path")
            name = RETAINED_PREFIX + relative
            need(name in indexed and name not in observed, "original-retention-member")
            observed.add(name)
            same(src["path"], EXTERNAL_ROOT + "/" + relative, "original-retention-source-path")
            need(type(dst["path"]) is str and dst["path"].startswith("/")
                 and dst["path"].endswith("/external-evidence/files/" + relative)
                 and ".." not in PurePosixPath(dst["path"]).parts,
                 "original-retention-destination-path")
            mode = src["filesystem_mode"]
            need(type(mode) is int and 0 <= mode <= 0o7777, "original-retention-filesystem-mode")
            same(dst["filesystem_mode"], mode, "original-retention-mode-preservation")
            logical_modes[name] = mode
            for key in ("bytes", "sha256", "git_blob"):
                same(src[key], indexed[name][key], "original-retention-source-" + key)
                same(dst[key], indexed[name][key], "original-retention-destination-" + key)
            total += indexed[name]["bytes"]
        same(observed, {name for name in indexed if name.startswith(RETAINED_PREFIX)},
             "original-retention-complete-member-set")
        same(retained["file_count"], len(rows), "original-retention-count")
        same(retained["total_bytes"], total, "original-retention-total-bytes")
        missing = sorted(set(SELECTED_MEMBERS) - set(indexed))
        need(set(missing) <= OPTIONAL_MEMBERS, "required-diagnostic-member-missing")
        phase_name = RETAINED_PREFIX + "phases/actual-source-component-review-carrier.json"
        phase = object_json(self.member(phase_name))
        same(phase["phase"], "actual-source-component-review-carrier", "original-review-phase-name")
        receipt_name = RETAINED_PREFIX + "restoration/restoration-receipt.json"
        restoration = object_json(self.member(receipt_name)) if receipt_name in indexed else None
        return {
            "original_workflow_steps": outcomes["steps"],
            "retained_file_count": len(rows), "retained_bytes": total,
            "original_filesystem_modes": logical_modes,
            "missing_optional_original_members": missing,
            "review_carrier_phase": {key: indexed[phase_name][key] for key in ("bytes", "sha256", "git_blob")},
            "review_carrier_phase_status_observed": phase.get("status"),
            "review_carrier_phase_returncode_observed": phase.get("returncode"),
            "restoration_receipt_present": restoration is not None,
            "restoration_receipt_status_observed": restoration.get("status") if restoration is not None else None,
            "review_carrier_exception_diagnosis": "NOT_INFERRED",
            "scope": "Exact original91fb carrier failure custody; genuine successful preceding phases remain separately qualified. No original receipt or log is converted into component, native or publication acceptance.",
        }

    def workspace_receipts(self):
        manifest_raw = self.member(WORKSPACE_MANIFEST_MEMBER)
        export_raw = self.member(WORKSPACE_EXPORT_MEMBER)
        manifest = object_json(manifest_raw)
        exported = object_json(export_raw)
        same(manifest["schema"], "p196.actual-source-preparation-workspace-files.v1",
             "workspace-manifest-schema")
        same(manifest["root"], "/workspace/library-files/.p196-review104", "workspace-original-root")
        same(manifest["original_raw_index_identity_claimed"], False, "workspace-original-index-scope")
        for key, expected in (
            ("schema", "p196.source-preparation-workspace-export.v1"),
            ("status", "SOURCE_WORKSPACE_RETAINED_NOT_ACCEPTED"),
            ("executed", True), ("controller_commit", CONTROL),
            ("run_id", str(RUN)), ("run_attempt", str(ATTEMPT)),
            ("source_root", "/workspace/library-files/.p196-review104"),
            ("native_verification", "not-run"), ("final_acceptance", False),
            ("canonical_applications", 0), ("main_updated", False),
            ("original_historical_receipts_recreated", False),
            ("all_archived_members_verified", True),
        ):
            same(exported[key], expected, "workspace-original-export-" + key)
        same(exported["archive"], {"path":"source-preparation-workspace.tar.gz",
                                  **LARGE_MEMBER_PIN}, "workspace-export-archive-binding")
        same(exported["manifest"], {"path":"workspace-members.json",**identity(manifest_raw)},
             "workspace-export-manifest-binding")
        rows = manifest["files"]
        need(type(rows) is list and len(rows) == MAX_WORKSPACE_MEMBERS,
             "workspace-exact-member-count")
        same(manifest["member_count"], len(rows), "workspace-manifest-member-count")
        same(exported["member_count"], len(rows), "workspace-export-member-count")
        lookup, names, regular_bytes, selected_bytes = {}, [], 0, 0
        for row in rows:
            self.remaining()
            need(type(row) is dict and type(row.get("path")) is str
                 and row.get("kind") in ("file", "directory", "symlink"), "workspace-row-kind")
            name, kind = row["path"], row["kind"]
            pure = PurePosixPath(name)
            need(name and pure.as_posix() == name and not pure.is_absolute()
                 and all(part not in (".", "..") for part in pure.parts)
                 and "\0" not in name and "\\" not in name and name not in lookup,
                 "workspace-original-member-path")
            keys = {"path","mode","mtime_ns","kind"}
            if kind != "directory":
                keys.add("identity")
            if kind == "symlink":
                keys.add("target")
            need(set(row) == keys and type(row["mode"]) is int and 0 <= row["mode"] <= 0o777
                 and type(row["mtime_ns"]) is int and row["mtime_ns"] >= 0,
                 "workspace-original-metadata")
            if kind != "directory":
                pin = row["identity"]
                need(type(pin) is dict and set(pin) == {"bytes","sha256","git_blob"}
                     and type(pin["bytes"]) is int and 0 <= pin["bytes"] <= MAX_WORKSPACE_EXPANDED_BYTES
                     and type(pin["sha256"]) is str and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"])
                     and type(pin["git_blob"]) is str and re.fullmatch(r"[0-9a-f]{40}", pin["git_blob"]),
                     "workspace-original-identity")
            if kind == "file":
                regular_bytes += row["identity"]["bytes"]
                need(regular_bytes <= MAX_WORKSPACE_EXPANDED_BYTES, "workspace-expanded-bound")
            elif kind == "symlink":
                need(type(row["target"]) is str, "workspace-link-target")
                same(identity(row["target"].encode("utf-8")), row["identity"],
                     "workspace-link-identity")
            lookup[name] = row
            names.append(name)
        same(names, sorted(names), "workspace-original-member-order")
        same(manifest["regular_file_bytes"], regular_bytes, "workspace-manifest-expanded-accounting")
        same(exported["regular_file_bytes"], regular_bytes, "workspace-export-expanded-accounting")
        for name in names:
            for parent in PurePosixPath(name).parents:
                if str(parent) != ".":
                    need(str(parent) in lookup and lookup[str(parent)]["kind"] == "directory",
                         "workspace-member-parent-kind")
        need("final_union/.git/index" in lookup
             and lookup["final_union/.git/index"]["kind"] == "file",
             "workspace-retained-index-required")
        same(manifest["new_materializer_index"], lookup["final_union/.git/index"],
             "workspace-exact-retained-index-row")
        exporter = lookup.get("continuation_preparation_01/controls/export_workspace.py")
        need(exporter is not None and exporter["kind"] == "file", "workspace-original-exporter")
        same(exporter["identity"], {
            "bytes":23550,"sha256":"81da48946bf8bcf9e410307348fec3327f76dfa68570e49a278b5e739d601c8b",
            "git_blob":"eaaa2afa07fce8a7742d45f59418edcff9843356"}, "workspace-exact-exporter-source")
        for name in WORKSPACE_SELECTED:
            need(name in lookup and lookup[name]["kind"] == "file", "selected-workspace-receipt-missing")
            selected_bytes += lookup[name]["identity"]["bytes"]
        need(selected_bytes <= MAX_SELECTED_WORKSPACE_BYTES, "selected-workspace-total-bound")
        archive_path = self.root / "original-files" / LARGE_MEMBER
        archive_before = archive_path.lstat()
        archive_id, _crc = self.file_identity(archive_path, LARGE_MEMBER_PIN["bytes"])
        same(archive_id, LARGE_MEMBER_PIN, "workspace-complete-archive-preimage")
        fields = ("st_dev","st_ino","st_mode","st_size","st_mtime_ns","st_ctime_ns")
        need(all(getattr(archive_before, key) == getattr(archive_path.lstat(), key)
                 for key in fields), "workspace-archive-changed-before-scan")
        selected, count, observed_regular_bytes = [], 0, 0
        fd = os.open(archive_path, os.O_RDONLY | os.O_NOFOLLOW)
        with os.fdopen(fd, "rb") as source:
            need(all(getattr(archive_before, key) == getattr(os.fstat(source.fileno()), key)
                     for key in fields), "workspace-archive-open-binding")
            with tarfile.open(fileobj=source, mode="r|gz") as packed:
                for member in packed:
                    self.remaining()
                    need(count < len(rows), "workspace-extra-tar-member")
                    row = rows[count]
                    same(member.name, row["path"], "workspace-tar-path-order")
                    same(member.mode, row["mode"], "workspace-tar-original-mode")
                    need(member.uid == 0 and member.gid == 0
                         and member.uname == "" and member.gname == "",
                         "workspace-tar-original-ownership")
                    need(set(member.pax_headers) <= {"path","linkpath","mtime"}
                         and all(type(value) is str and len(value.encode("utf-8")) <= 8192
                                 for value in member.pax_headers.values()), "workspace-pax-metadata")
                    if row["kind"] == "file":
                        need(member.isreg() and member.size == row["identity"]["bytes"],
                             "workspace-tar-file-metadata")
                        observed_regular_bytes += member.size
                        need(observed_regular_bytes <= MAX_WORKSPACE_EXPANDED_BYTES,
                             "workspace-tar-expanded-bound")
                        if member.name in WORKSPACE_SELECTED:
                            stream = packed.extractfile(member)
                            need(stream is not None, "selected-workspace-stream")
                            pieces, size = [], 0
                            with stream:
                                while True:
                                    self.remaining()
                                    chunk = stream.read(65536)
                                    if not chunk:
                                        break
                                    size += len(chunk)
                                    need(size <= row["identity"]["bytes"]
                                         and size <= MAX_SELECTED_WORKSPACE_BYTES,
                                         "selected-workspace-body-bound")
                                    pieces.append(chunk)
                            raw = b"".join(pieces)
                            same(identity(raw), row["identity"], "selected-workspace-original-identity")
                            text = raw.decode("utf-8")
                            same(text.encode("utf-8"), raw, "selected-workspace-exact-utf8")
                            object_json(raw)
                            need(self.token.encode() not in raw and SECRET_TEXT.search(raw) is None,
                                 "selected-workspace-secret-output-blocked")
                            copy_id = self.put("selected-workspace-receipts/" + member.name, raw)
                            same(copy_id, row["identity"], "selected-workspace-copy-identity")
                            selected.append({"path":member.name,"kind":"file",
                                             "original_filesystem_mode":row["mode"],
                                             "original_mtime_ns":row["mtime_ns"],
                                             "identity":copy_id,"complete_utf8":text})
                    elif row["kind"] == "symlink":
                        need(member.issym() and member.size == 0
                             and member.linkname == row["target"], "workspace-tar-symlink-metadata")
                    else:
                        need(member.isdir() and member.size == 0, "workspace-tar-directory-metadata")
                    count += 1
                # Only canonical zero padding is permitted after the exact manifest census.
                padding = 0
                while True:
                    self.remaining()
                    tail = packed.fileobj.read(65536)
                    if not tail:
                        break
                    padding += len(tail)
                    need(padding <= 1024 * 1024 and not any(tail), "workspace-tar-padding")
            need(all(getattr(archive_before, key) == getattr(os.fstat(source.fileno()), key)
                     == getattr(archive_path.lstat(), key) for key in fields),
                 "workspace-archive-changed-during-scan")
        same(count, len(rows), "workspace-complete-tar-member-count")
        same(observed_regular_bytes, regular_bytes, "workspace-complete-tar-expanded-accounting")
        same(sorted(row["path"] for row in selected), sorted(WORKSPACE_SELECTED),
             "workspace-three-original-receipts")
        same(sum(row["identity"]["bytes"] for row in selected), selected_bytes,
             "workspace-selected-accounting")
        return {
            "schema":"p196.original91fb-selected-workspace-receipts.v1",
            "status":"COMPLETE_ORIGINAL_RECEIPT_CUSTODY_NOT_ACCEPTANCE",
            "workspace_archive":{"path":LARGE_MEMBER,**archive_id},
            "workspace_manifest":{"path":WORKSPACE_MANIFEST_MEMBER,**identity(manifest_raw)},
            "workspace_export_receipt":{"path":WORKSPACE_EXPORT_MEMBER,**identity(export_raw)},
            "verified_original_metadata_records":count,"regular_file_bytes":regular_bytes,
            "selected_original_count":3,"selected_original_bytes":selected_bytes,
            "files":selected,"outer_zip_member_counts_unchanged":True,
            "arbitrary_members_extracted":False,"archived_code_executed":False,
            "unselected_file_body_hashes_recomputed":False,
            "custody_scope":"Complete exact pinned archive retained; all original member path/type/mode/size metadata matched. Only the three declared complete UTF8 receipts are copied and exposed.",
            "original_run_conclusion":"failure","native_acceptance":"NOT_CLAIMED",
        }

    def emit(self, marker, value, *, cleanup=False):
        if not cleanup:
            self.remaining()
        raw = (marker + " " + json.dumps(value, ensure_ascii=True,
                                       sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()
        need(self.stdout_bytes + len(raw) <= MAX_STDOUT_BYTES, "stdout-frame-limit")
        sys.stdout.buffer.write(raw)
        sys.stdout.buffer.flush()
        self.stdout_bytes += len(raw)

    def frames(self):
        indexed = {item["path"]: item for item in self.files}
        transfers = [dict(indexed[name], role="original-member", diagnostic_role=SELECTED_MEMBERS[name])
                     for name in sorted(SELECTED_MEMBERS) if name in indexed]
        inventory_path = self.root / "original-files-manifest.json"
        inventory = identity(inventory_path.read_bytes())
        transfers.append(dict(inventory, path="original-files-manifest.json",
                              role="verified-full-member-inventory"))
        missing = [{"path": name, "diagnostic_role": SELECTED_MEMBERS[name],
                    "required": name not in OPTIONAL_MEMBERS}
                   for name in sorted(set(SELECTED_MEMBERS) - set(indexed))]
        zip_info, _zip_crc = self.file_identity(self.root / "original-artifact.zip", ZIP_BYTES)
        same(zip_info["bytes"], ZIP_BYTES, "frame-original-zip-length")
        same(zip_info["sha256"], ZIP_SHA256, "frame-original-zip-sha256")
        zip_custody = dict(zip_info, path="original-artifact.zip",
                          complete_local_body_retained=True, stdout_body_included=False)

        def transferred_bytes(item):
            if item["role"] == "verified-full-member-inventory":
                return inventory_path.read_bytes()
            return self.member(item["path"])

        # Full unselected members and the original ZIP remain in uploaded evidence.
        # Never truncate, redact, reconstruct or silently replace any selected original.
        selected_bytes = 0
        for item in transfers:
            self.remaining()
            need(item["bytes"] <= MAX_SELECTED_FILE_BYTES, "selected-original-file-output-bound")
            selected_bytes += item["bytes"]
            need(selected_bytes <= MAX_SELECTED_BYTES, "selected-original-output-bound")
            raw = transferred_bytes(item)
            same(identity(raw), {key: item[key] for key in ("bytes", "sha256", "git_blob")},
                 "frame-preimage")
            need(self.token.encode() not in raw and SECRET_TEXT.search(raw) is None,
                 "original-body-secret-output-blocked")
        manifest_value = {
            "schema": "p196.restoration-failure-selected-original-transfer.v1",
            "original_member_count": len(self.files),
            "selected_original_member_count": len(transfers) - 1,
            "unexposed_original_member_count": len(self.files) - len(transfers) + 1,
            "files": transfers, "missing_selected_members": missing,
            "full_member_inventory": inventory, "original_zip_custody": zip_custody,
            "original_zip_stdout_body_included": False, "zip_reconstructed": False,
            "unexposed_scope": "Complete original ZIP and every inventoried member are retained locally for artifact upload; their bodies are not claimed as stdout content.",
        }
        transfer_manifest = self.put("original-transfer-manifest.json", json_bytes(manifest_value))
        begin = dict(manifest_value,
            schema="p196.restoration-failure-selected-base64-frames.v1",
            artifact_id=ARTIFACT, run_id=RUN, run_attempt=ATTEMPT, job_id=JOB,
            zip_sha256=ZIP_SHA256, transfer_manifest=transfer_manifest,
            native_acceptance="NOT_CLAIMED", original_run_conclusion="failure")
        records = [("P196_ORIGINAL_FILES_BEGIN", begin)]
        for index, item in enumerate(transfers):
            raw = transferred_bytes(item)
            count = max(1, (len(raw) + FRAME_BYTES - 1) // FRAME_BYTES)
            for part in range(count):
                offset = part * FRAME_BYTES
                chunk = raw[offset:offset + FRAME_BYTES]
                records.append(("P196_ORIGINAL_FILE_FRAME", {
                    "file_index": index, "path": item["path"], "role": item["role"],
                    "part": part, "parts": count,
                    "offset_bytes": offset, "decoded_bytes": len(chunk),
                    "file_bytes": item["bytes"], "file_sha256": item["sha256"],
                    "chunk_sha256": hashlib.sha256(chunk).hexdigest(),
                    "base64": base64.b64encode(chunk).decode("ascii"),
                }))
        records.append(("P196_ORIGINAL_FILES_END", {
            "artifact_id": ARTIFACT, "complete_files": len(transfers),
            "complete_selected_original_members": len(transfers) - 1,
            "full_original_member_count_retained": len(self.files),
            "complete_original_zip_stdout_bodies": 0, "original_zip_custody": zip_custody,
            "complete_bytes": selected_bytes, "members_manifest": inventory,
            "transfer_manifest": transfer_manifest, "zip_reconstructed": False,
            "original_run_conclusion": "failure", "native_acceptance": "NOT_CLAIMED",
        }))
        planned = sum(len((marker + " " + json.dumps(value, ensure_ascii=True,
                          sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode())
                      for marker, value in records)
        need(planned + MAX_TERMINAL_STDOUT_BYTES + 4096 <= MAX_STDOUT_BYTES,
             "complete-selected-frame-budget")
        self.put("stdout-frame-plan.json", json_bytes({
            "selected_complete_bytes": selected_bytes, "framed_stdout_bytes": planned,
            "stdout_limit_bytes": MAX_STDOUT_BYTES,
            "reserved_terminal_bytes": MAX_TERMINAL_STDOUT_BYTES + 4096,
            "selected_original_members": len(transfers) - 1,
            "missing_selected_members": missing, "zip_body_in_stdout": False}))
        for marker, value in records:
            self.emit(marker, value)

    def terminal_receipt_frames(self, raw):
        need(len(raw) <= MAX_TERMINAL_RECEIPT_BYTES, "terminal-receipt-byte-bound")
        need(self.token.encode() not in raw and SECRET_TEXT.search(raw) is None,
             "terminal-receipt-secret-output-blocked")
        same((self.root / "inspection-receipt.json").read_bytes(), raw, "terminal-receipt-readback")
        info = identity(raw)
        count = max(1, (len(raw) + FRAME_BYTES - 1) // FRAME_BYTES)
        records = [("P196_INSPECTION_RECEIPT_BEGIN", {
            "schema": "p196.original-failure-inspection-terminal-receipt-frames.v1",
            "path": "inspection-receipt.json", "identity": info, "parts": count})]
        for part in range(count):
            offset = part * FRAME_BYTES
            chunk = raw[offset:offset + FRAME_BYTES]
            records.append(("P196_INSPECTION_RECEIPT_FRAME", {
                "part": part, "parts": count, "offset_bytes": offset, "decoded_bytes": len(chunk),
                "chunk_sha256": hashlib.sha256(chunk).hexdigest(),
                "base64": base64.b64encode(chunk).decode("ascii")}))
        records.append(("P196_INSPECTION_RECEIPT_END", {
            "path": "inspection-receipt.json", "identity": info, "complete_parts": count}))
        planned = sum(len((marker + " " + json.dumps(value, ensure_ascii=True,
                          sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode())
                      for marker, value in records)
        need(planned <= MAX_TERMINAL_STDOUT_BYTES
             and self.stdout_bytes + planned + 4096 <= MAX_STDOUT_BYTES,
             "terminal-receipt-frame-bound")
        for marker, value in records:
            self.emit(marker, value, cleanup=True)
        return info



def interrupted(signum, _frame):
    raise InspectionFailure("inspection-deadline-or-signal-%d" % signum)


def main():
    token = os.environ.pop("GH_TOKEN", "")
    inspector = None
    root = None
    receipt = {
        "schema": "p196.original-source-restoration-failure-artifact-inspection.v1",
        "status": "STARTED", "started_at": now(), "original_run_id": RUN,
        "original_attempt": ATTEMPT, "original_job_id": JOB,
        "original_conclusion": "failure", "artifact_id": ARTIFACT,
        "native_executed": False, "cache_modified": False, "main_updated": False,
        "source_mutated": False, "proof_acceptance": "NOT_CLAIMED",
        "bounds": {"total_seconds": DEADLINE_SECONDS, "http_seconds": HTTP_SECONDS,
                   "wire_bytes": MAX_WIRE_BYTES, "expanded_bytes": MAX_EXPANDED_BYTES,
                   "per_file_bytes": MAX_FILE_BYTES, "stdout_bytes": MAX_STDOUT_BYTES,
                   "archive_entries": MAX_ENTRIES, "archive_files": MAX_FILES,
                   "selected_file_bytes": MAX_SELECTED_FILE_BYTES,
                   "selected_total_bytes": MAX_SELECTED_BYTES,
                   "terminal_receipt_bytes": MAX_TERMINAL_RECEIPT_BYTES,
                   "large_member_exception": {"path":LARGE_MEMBER, **LARGE_MEMBER_PIN},
                   "workspace_metadata_members": MAX_WORKSPACE_MEMBERS,
                   "workspace_expanded_bytes": MAX_WORKSPACE_EXPANDED_BYTES,
                   "workspace_selected_receipts": 3,
                   "workspace_selected_total_bytes": MAX_SELECTED_WORKSPACE_BYTES,
                   "initial_free_bytes": MIN_FREE_BYTES},
    }
    exit_code = 1
    terminal_receipt = None
    try:
        need(16 <= len(token) <= 4096 and "\n" not in token and "\r" not in token, "github-token-input")
        same(os.environ.get("GITHUB_REPOSITORY"), REPOSITORY, "inspection-repository")
        same(os.environ.get("GITHUB_EVENT_NAME"), "push", "inspection-event")
        same(os.environ.get("GITHUB_REF"), "refs/heads/" + INSPECTION_BRANCH, "inspection-branch")
        need(re.fullmatch(r"[0-9a-f]{40}", os.environ.get("GITHUB_SHA", "")) is not None,
             "inspection-controller-sha")
        for key in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"):
            need(re.fullmatch(r"[1-9][0-9]{0,19}", os.environ.get(key, "")) is not None,
                 "inspection-runtime-id")
        temporary = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
        outer = temporary / EVIDENCE_NAME
        same(Path(os.environ["P196_EVIDENCE"]), outer, "inspection-evidence-root")
        need(outer.is_dir() and not outer.is_symlink(), "inspection-evidence-directory")
        root = outer / "inspection"
        root.mkdir(mode=0o700)
        inspector = Inspector(root, token)
        receipt["inspection_execution"] = {
            key: os.environ[key] for key in (
                "GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_REF"
            )
        }
        storage = shutil.disk_usage(root)
        receipt["storage"] = {"initial_free_bytes":storage.free,
                              "minimum_free_bytes":MIN_FREE_BYTES}
        inspector.put("inspection-started.json", json_bytes(receipt))
        need(storage.free >= MIN_FREE_BYTES, "initial-free-space-bound")
        for signum in (signal.SIGALRM, signal.SIGTERM, signal.SIGINT):
            signal.signal(signum, interrupted)
        signal.setitimer(signal.ITIMER_REAL, DEADLINE_SECONDS)
        receipt["provider_binding"] = inspector.provider_bindings()
        zip_path = inspector.acquire_zip()
        inspector.inspect_zip(zip_path)
        # Frames preserve exact verified bytes even if the later context check fails.
        inspector.frames()
        receipt["complete_selected_original_file_frames"] = True
        receipt["complete_full_member_inventory_frame"] = True
        receipt["complete_original_zip_frames"] = False
        receipt["complete_original_zip_retained"] = True
        receipt["original_context"] = inspector.original_context()
        receipt["original_workspace_receipts"] = inspector.workspace_receipts()
        receipt["status"] = "INSPECTED_ORIGINAL_FAILURE_ARTIFACT"
        exit_code = 0
    except BaseException as error:
        receipt["status"] = "INSPECTION_FAILED"
        receipt["error_type"] = type(error).__name__
        if isinstance(error, InspectionFailure):
            receipt["error_code"] = str(error)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        receipt["finished_at"] = now()
        receipt["exit_code"] = exit_code
        if inspector is not None:
            receipt["network"] = inspector.network
            receipt["streamed_original_zip_custody"] = inspector.zip_download
            receipt["outer_member_copy_in_progress"] = inspector.member_copy_in_progress
            receipt["retained_original_files"] = inspector.files
            receipt["wire_bytes_observed"] = inspector.wire_bytes
            receipt["stdout_bytes_observed"] = inspector.stdout_bytes
            receipt["stdout_observation_scope"] = "Before the bounded terminal receipt transfer."
            receipt["elapsed_seconds"] = round(time.monotonic() - inspector.start, 6)
            try:
                receipt["terminal_json_encoding"] = "Compact JSON; complete original fields and selected UTF8 bodies are unchanged."
                terminal_raw = (json.dumps(receipt, ensure_ascii=True, sort_keys=True,
                                           separators=(",", ":"), allow_nan=False) + "\n").encode()
                inspector.put("inspection-receipt.json", terminal_raw)
                terminal_receipt = inspector.terminal_receipt_frames(terminal_raw)
            except BaseException as error:
                receipt["status_before_custody_failure"] = receipt["status"]
                receipt["status"] = "INSPECTION_CUSTODY_FAILED"
                exit_code = exit_code or 74
                print("P196_INSPECTION_CUSTODY_FAILURE " + type(error).__name__, flush=True)
        print("P196_INSPECTION_RESULT " + json.dumps({
            "status": receipt["status"], "exit_code": exit_code,
            "original_run_conclusion": "failure", "native_acceptance": "NOT_CLAIMED",
            "original_file_count_retained": len(inspector.files) if inspector else 0,
            "terminal_receipt": terminal_receipt,
            "terminal_receipt_frames_complete": terminal_receipt is not None,
        }, sort_keys=True), flush=True)
        token = ""
    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
