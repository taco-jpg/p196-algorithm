#!/usr/bin/env python3
"""Inspect one pinned failed cleanup artifact; never execute its contents."""
from __future__ import annotations

import base64
import datetime as dt
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import signal
import stat
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
import zlib

REPOSITORY = "taco-jpg/p196-algorithm"
REPOSITORY_ID = 1417407400
RUN = 51756802981
ATTEMPT = 1
JOB = 160002389925
CONTROL = "ff09410a26419228676a787d9c6fe4cfd26ce5b4"
CONTROL_TREE = "b46ef0ce9049fdc2d7222c2d2839ec2cfd98701d"
ORIGINAL_BRANCH = "maintenance/subject-migration-native-queue-cleanup-20261225"
INSPECTION_BRANCH = "maintenance/subject-migration-native-queue-cleanup-inspection-20261225"
TARGET_RUN = 51707347346
TARGET_ORIGINAL_JOB = 159842882098
TARGET_CONTROL = "c77d7a56b92eaf1f47e05308f72dcb49aff22016"
TARGET_CONTROL_TREE = "cdc15f9d15fe1eae2fdadc3d8f5b0e348af7f20d"
ARTIFACT = 17836548784
ARTIFACT_NAME = "native-queue-cleanup-51707347346-51756802981-1"
ZIP_BYTES = 61688
ZIP_SHA256 = "492ad49223f61630cd5d3914fe5c0d050149943b4750eeb54329d946f7605a9d"
API = "https://api.github.com/repos/" + REPOSITORY
EVIDENCE_NAME = "native-queue-cleanup-inspection-51756802981-1"
CLEANUP_SOURCE = {
    "bytes": 23161,
    "sha256": "ae8b7ee82356345036f8388f723cdd41d12522a4efcbcd90f098ded3192d15cd",
    "git_blob": "d44837f67b4e1e514ec64f19427e4e70288de71c",
}
MAX_API_BYTES = 1024 * 1024
MAX_WIRE_BYTES = 6 * 1024 * 1024
MAX_FILE_BYTES = 2 * 1024 * 1024
MAX_EXPANDED_BYTES = 16 * 1024 * 1024
MAX_STDOUT_BYTES = 24 * 1024 * 1024
FRAME_BYTES = 12 * 1024
DEADLINE_SECONDS = 240
HTTP_SECONDS = 30
SAFE_NAME = re.compile(r"[a-z0-9][a-z0-9._/-]{0,159}\Z")
SECRET_TEXT = re.compile(
    rb"(?:\bgh[pousr]_[A-Za-z0-9]{20,}|\bgithub_pat_[A-Za-z0-9_]{20,}"
    rb"|\b(?:authorization|proxy-authorization)\s*:\s*(?:bearer|token)\s+\S+"
    rb"|https?://[^\s\"<>]*[?&](?:sig|signature|x-amz-signature|x-goog-signature|access_token|token)=)",
    re.I,
)
REQUIRED_FILES = {
    "job-started.json", "job-outcomes.json", "cleanup-source-guard.json",
    "cancel_stalled_retry.py", "cleanup-stdio.log", "cleanup-process.json",
    "cleanup/started.json", "cleanup/preflight-1.json", "cleanup/preflight-2.json",
    "cleanup/cancel-request-intent.json", "cleanup/cleanup-receipt.json",
}
PROVIDER_MEMBER = re.compile(
    r"cleanup/provider/(0[1-9]|1[0-9]|2[0-6])-"
    r"(original-controller|preflight-[12]-(?:branch|original-jobs|latest-jobs|latest-run)"
    r"|cancel-response|poll-[1-8]-(?:latest-run|latest-jobs))"
    r"\.(body|response\.json)\Z"
)
POLL_MEMBER = re.compile(r"cleanup/poll-[1-8]\.json\Z")
MAX_REGULAR_FILES = 71
ALLOWED_DIRECTORIES = {"cleanup/", "cleanup/provider/"}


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

    def request(self, label, url, cap, *, authenticated, redirect=False):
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
        headers = {"User-Agent": "p196-original-cleanup-artifact-inspector",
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
            ("event", "push"), ("name", "Cancel owned stalled native retry"),
            ("path", ".github/workflows/subject-migration.yml"), ("workflow_id", 467499073),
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
            ("id", JOB), ("run_id", RUN), ("run_attempt", ATTEMPT), ("name", "queue_cleanup"),
            ("head_sha", CONTROL), ("head_branch", ORIGINAL_BRANCH),
            ("status", "completed"), ("conclusion", "failure"),
        ):
            same(job[key], value, "original-job-" + key)
        steps = job["steps"]
        need(type(steps) is list and len({step["name"] for step in steps}) == len(steps),
             "original-job-step-names")
        for name, expected in (
            ("Check the exact stalled queue and request cancellation at most once", "failure"),
            ("Retain cleanup outcomes after every result", "success"),
            ("Upload complete cleanup intent and provider custody", "success"),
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
            ("created_at", "2026-12-25T08:41:13Z"),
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
        try:
            raw = self.request("artifact-signed-download", signed, ZIP_BYTES, authenticated=False)
        finally:
            signed = None
        self.put("original-artifact.zip", raw)
        same(len(raw), ZIP_BYTES, "original-zip-length")
        same(hashlib.sha256(raw).hexdigest(), ZIP_SHA256, "original-zip-sha256")
        return self.root / "original-artifact.zip"

    def inspect_zip(self, path):
        with zipfile.ZipFile(path, "r") as archive:
            entries = archive.infolist()
            need(len(REQUIRED_FILES) <= len(entries) <= MAX_REGULAR_FILES + len(ALLOWED_DIRECTORIES),
                 "zip-entry-count")
            names, folded, regular, expanded = set(), set(), [], 0
            for item in entries:
                self.remaining()
                name = item.filename
                same(item.orig_filename, name, "zip-filename-normalization")
                need(SAFE_NAME.fullmatch(name) is not None and "\\" not in name
                     and all(part not in ("", ".", "..") for part in name.rstrip("/").split("/"))
                     and not PurePosixPath(name).is_absolute(), "zip-path")
                need(name not in names and name.casefold() not in folded, "zip-duplicate-path")
                names.add(name)
                folded.add(name.casefold())
                need(not item.flag_bits & 1 and item.compress_type in
                     (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED), "zip-encryption-or-compression")
                kind = stat.S_IFMT(item.external_attr >> 16)
                need(item.create_system in (0, 3), "zip-origin-system")
                if item.is_dir():
                    need(name in ALLOWED_DIRECTORIES and kind in (0, stat.S_IFDIR)
                         and item.file_size == 0 and item.CRC == 0, "zip-directory")
                    same(archive.read(item), b"", "zip-directory-body")
                    continue
                need(kind in (0, stat.S_IFREG), "zip-special-file")
                need(0 <= item.file_size <= MAX_FILE_BYTES and item.compress_size <= ZIP_BYTES,
                     "zip-file-size")
                expanded += item.file_size
                need(expanded <= MAX_EXPANDED_BYTES, "zip-expanded-limit")
                regular.append(item)
            need(len(REQUIRED_FILES) <= len(regular) <= MAX_REGULAR_FILES, "zip-regular-file-count")
            actual = {item.filename for item in regular}
            need(REQUIRED_FILES <= actual, "zip-required-files")
            need(all(name in REQUIRED_FILES or PROVIDER_MEMBER.fullmatch(name) is not None
                     or POLL_MEMBER.fullmatch(name) is not None for name in actual),
                 "zip-producer-layout")
            # Exact membership is additionally bound to the retained original receipt below.
            for item in sorted(regular, key=lambda entry: entry.filename):
                self.remaining()
                chunks, size, crc = [], 0, 0
                with archive.open(item, "r") as stream:
                    while True:
                        self.remaining()
                        chunk = stream.read(65536)
                        if not chunk:
                            break
                        size += len(chunk)
                        need(size <= item.file_size and size <= MAX_FILE_BYTES, "zip-expanded-file")
                        crc = zlib.crc32(chunk, crc)
                        chunks.append(chunk)
                raw = b"".join(chunks)
                same(size, item.file_size, "zip-member-length")
                same(crc & 0xffffffff, item.CRC, "zip-member-crc")
                info = self.put("original-files/" + item.filename, raw)
                info.update(path=item.filename, crc32="%08x" % item.CRC,
                            compressed_bytes=item.compress_size)
                self.files.append(info)
            same(sum(item["bytes"] for item in self.files), expanded, "zip-expanded-accounting")
        self.put("original-files-manifest.json", json_bytes({
            "schema": "p196.original-cleanup-artifact-members.v1",
            "artifact_id": ARTIFACT, "zip_bytes": ZIP_BYTES, "zip_sha256": ZIP_SHA256,
            "regular_files": self.files, "regular_file_count": len(self.files),
            "expanded_bytes": expanded, "native_acceptance": "NOT_CLAIMED",
        }))

    def member(self, name):
        return (self.root / "original-files" / name).read_bytes()

    def original_context(self):
        # Read retained bytes only. None of the original Python or API routes is executed.
        same(identity(self.member("cancel_stalled_retry.py")), CLEANUP_SOURCE,
             "original-cleanup-source")
        guard = object_json(self.member("cleanup-source-guard.json"))
        for key in ("expected", "observed"):
            same(guard[key], CLEANUP_SOURCE, "original-source-guard-" + key)
        same(guard["equal"], True, "original-source-guard-result")
        started = object_json(self.member("job-started.json"))
        outcomes = object_json(self.member("job-outcomes.json"))
        for value in (started, outcomes):
            for key, expected in (
                ("cleanup_control_commit", CONTROL), ("cleanup_run_id", str(RUN)),
                ("cleanup_run_attempt", str(ATTEMPT)), ("target_run_id", TARGET_RUN),
                ("original_failed_job_id", TARGET_ORIGINAL_JOB),
                ("original_failed_job_conclusion", "failure"),
                ("native_retry_requested", False), ("force_cancel", False),
                ("main_updated", False),
            ):
                same(value[key], expected, "original-job-member-" + key)
        same(started["schema"], "p196.owned-queue-cleanup-job.v1", "original-start-schema")
        same(outcomes["schema"], "p196.owned-queue-cleanup-outcomes.v1", "original-outcomes-schema")
        same(outcomes["steps"]["cleanup"], {"outcome": "failure", "conclusion": "failure"},
             "original-cleanup-step-failure")
        process = object_json(self.member("cleanup-process.json"))
        same(process["schema"], "p196.owned-queue-cleanup-process.v1", "original-process-schema")
        same(process["exit_code"], 1, "original-process-exit")
        same(process["target_run_id"], TARGET_RUN, "original-process-target")
        receipt = object_json(self.member("cleanup/cleanup-receipt.json"))
        for key, expected in (
            ("schema", "p196.owned-queued-native-retry-cleanup.v1"),
            ("status", "POST_CONFLICT_TERMINAL_UNCONFIRMED"), ("repository", REPOSITORY),
            ("target_run_id", TARGET_RUN), ("original_failed_job_id", TARGET_ORIGINAL_JOB),
            ("original_failed_job_conclusion", "failure"), ("cancel_post_attempts", 1),
            ("cancel_http_status", 409), ("post_disposition", "CONFLICT"), ("exit_code", 1),
            ("terminal_cancelled_observed", False), ("force_cancel", False),
            ("native_retry_requested", False), ("native_execution_by_this_helper", False),
            ("source_or_ref_or_main_write", False),
            ("cancellation_causation", "NOT_ESTABLISHED_BY_POST_AND_READ_OBSERVATIONS"),
        ):
            same(receipt[key], expected, "original-receipt-" + key)
        execution = {"GITHUB_SHA": CONTROL, "GITHUB_RUN_ID": str(RUN),
                     "GITHUB_RUN_ATTEMPT": str(ATTEMPT),
                     "GITHUB_REF": "refs/heads/" + ORIGINAL_BRANCH}
        same(receipt["cleanup_execution"], execution, "original-cleanup-execution")
        inner_started = object_json(self.member("cleanup/started.json"))
        same(inner_started["cleanup_execution"], execution, "original-started-execution")
        same(inner_started["schema"], receipt["schema"], "original-started-schema")
        same(inner_started["target_run_id"], TARGET_RUN, "original-started-target")

        intent_name = "cleanup/cancel-request-intent.json"
        intent_raw = self.member(intent_name)
        same(receipt["request_intent"],
             {"path": "cancel-request-intent.json", **identity(intent_raw)},
             "original-intent-identity")
        intent = object_json(intent_raw)
        for key, expected in (
            ("schema", "p196.owned-queued-retry-cancel-intent.v1"),
            ("repository", REPOSITORY), ("run_id", TARGET_RUN),
            ("expected_attempt_before_post", 1), ("method", "POST"),
            ("route", "/actions/runs/51707347346/cancel"), ("maximum_post_attempts", 1),
            ("controller_commit", TARGET_CONTROL), ("controller_tree", TARGET_CONTROL_TREE),
            ("original_failed_job_id", TARGET_ORIGINAL_JOB), ("force_cancel", False),
            ("retry_or_reactivation", False), ("status", "INTENT_ONLY_NOT_A_PROVIDER_RESULT"),
        ):
            same(intent[key], expected, "original-intent-" + key)
        same(intent["failure_references"], receipt["failure_references"],
             "original-historical-failure-references")
        same(intent["race_scope"], receipt["race_scope"], "original-race-qualification")
        same(intent["preflight_rounds"], receipt["preflights"], "original-intent-preflights")

        expected_files = set(REQUIRED_FILES)
        network = receipt["network"]
        need(type(network) is list and 10 <= len(network) <= 26, "original-request-count")
        posts = []
        for sequence, record in enumerate(network, 1):
            same(record["sequence"], sequence, "original-request-order")
            route, method = record["route"], record["method"]
            if route == "cancel":
                same(method, "POST", "original-cancel-method")
                posts.append(record)
            else:
                need(route in {"controller", "branch", "original_jobs", "latest_jobs", "latest_run"},
                     "original-observed-route")
                same(method, "GET", "original-read-method")
            body_name = "cleanup/" + record["raw_response"]["path"]
            match = PROVIDER_MEMBER.fullmatch(body_name)
            need(match is not None and match.group(3) == "body", "original-response-path")
            same(int(match.group(1)), sequence, "original-response-file-sequence")
            raw = self.member(body_name)
            same(record["raw_response"],
                 {"path": body_name.removeprefix("cleanup/"), **identity(raw)},
                 "original-response-body-identity")
            meta_name = body_name[:-5] + ".response.json"
            same(object_json(self.member(meta_name)), record, "original-response-metadata")
            expected_files.update((body_name, meta_name))
        same(len(posts), 1, "original-single-post")
        post = posts[0]
        same(post["http_status"], 409, "original-post-http-409")
        same(post["response_complete"], True, "original-post-body-complete")
        same(post["raw_response"]["path"], "provider/10-cancel-response.body",
             "original-cancel-body-path")
        preflights = receipt["preflights"]
        need(type(preflights) is list and len(preflights) == 2, "original-preflight-count")
        for number, value in enumerate(preflights, 1):
            same(value["round"], number, "original-preflight-order")
            same(value["status"], "ELIGIBLE_OBSERVED", "original-preflight-status")
            same(object_json(self.member("cleanup/preflight-%d.json" % number)), value,
                 "original-preflight-file")
        polls = receipt["polls"]
        need(type(polls) is list and len(polls) <= 8, "original-poll-count")
        for number, value in enumerate(polls, 1):
            name = "cleanup/poll-%d.json" % number
            same(value["poll"], number, "original-poll-order")
            same(value["terminal_cancelled_observed"], False, "original-poll-no-cancellation")
            same(object_json(self.member(name)), value, "original-poll-file")
            expected_files.add(name)
        same({item["path"] for item in self.files}, expected_files, "original-exact-custody-files")
        return {
            "observed_cleanup_status": receipt["status"],
            "observed_cancel_post_attempts": receipt["cancel_post_attempts"],
            "observed_cancel_http_status": receipt["cancel_http_status"],
            "terminal_cancelled_observed_by_original_cleanup": False,
            "original_provider_409_body": post["raw_response"],
            "original_request_intent": receipt["request_intent"],
            "original_request_count": len(network), "original_poll_count": len(polls),
            "exact_original_member_set_bound_to_receipt": True,
            "original_cleanup_run_conclusion": "failure",
            "target_original_failed_job_id": TARGET_ORIGINAL_JOB,
            "target_original_failed_job_conclusion": "failure",
            "cancellation_causation": receipt["cancellation_causation"],
            "scope": "Original cleanup custody only; no new target-state or cancellation observation.",
        }

    def emit(self, marker, value):
        self.remaining()
        raw = (marker + " " + json.dumps(value, ensure_ascii=True,
                                       sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()
        need(self.stdout_bytes + len(raw) <= MAX_STDOUT_BYTES, "stdout-frame-limit")
        sys.stdout.buffer.write(raw)
        sys.stdout.buffer.flush()
        self.stdout_bytes += len(raw)

    def frames(self):
        # Check all bodies before printing any original bytes. Do not redact or alter them.
        for item in self.files:
            self.remaining()
            raw = self.member(item["path"])
            same(identity(raw), {key: item[key] for key in ("bytes", "sha256", "git_blob")},
                 "frame-preimage")
            raw.decode("utf-8")  # Assert the original text encoding without changing its bytes.
            need(self.token.encode() not in raw and SECRET_TEXT.search(raw) is None,
                 "original-body-secret-output-blocked")
        self.emit("P196_ORIGINAL_FILES_BEGIN", {
            "schema": "p196.original-artifact-base64-frames.v1", "artifact_id": ARTIFACT,
            "run_id": RUN, "run_attempt": ATTEMPT, "job_id": JOB,
            "zip_sha256": ZIP_SHA256, "files": self.files,
            "native_acceptance": "NOT_CLAIMED", "original_run_conclusion": "failure",
        })
        for index, item in enumerate(self.files):
            raw = self.member(item["path"])
            count = max(1, (len(raw) + FRAME_BYTES - 1) // FRAME_BYTES)
            for part in range(count):
                offset = part * FRAME_BYTES
                chunk = raw[offset:offset + FRAME_BYTES]
                self.emit("P196_ORIGINAL_FILE_FRAME", {
                    "file_index": index, "path": item["path"], "part": part, "parts": count,
                    "offset_bytes": offset, "decoded_bytes": len(chunk),
                    "file_bytes": item["bytes"], "file_sha256": item["sha256"],
                    "chunk_sha256": hashlib.sha256(chunk).hexdigest(),
                    "base64": base64.b64encode(chunk).decode("ascii"),
                })
        self.emit("P196_ORIGINAL_FILES_END", {
            "artifact_id": ARTIFACT, "complete_files": len(self.files),
            "complete_bytes": sum(item["bytes"] for item in self.files),
            "members_manifest": identity((self.root / "original-files-manifest.json").read_bytes()),
            "original_run_conclusion": "failure", "native_acceptance": "NOT_CLAIMED",
        })


def interrupted(signum, _frame):
    raise InspectionFailure("inspection-deadline-or-signal-%d" % signum)


def main():
    token = os.environ.pop("GH_TOKEN", "")
    inspector = None
    root = None
    receipt = {
        "schema": "p196.original-cleanup-failure-artifact-inspection.v1",
        "status": "STARTED", "started_at": now(), "original_run_id": RUN,
        "original_attempt": ATTEMPT, "original_job_id": JOB,
        "original_conclusion": "failure", "artifact_id": ARTIFACT,
        "native_executed": False, "cache_modified": False, "main_updated": False,
        "source_mutated": False, "proof_acceptance": "NOT_CLAIMED",
        "cancellation_requested_by_this_helper": False, "retry_requested": False,
        "original_cleanup_http_status_expected": 409,
        "target_native_run_id": TARGET_RUN,
        "bounds": {"total_seconds": DEADLINE_SECONDS, "http_seconds": HTTP_SECONDS,
                   "wire_bytes": MAX_WIRE_BYTES, "expanded_bytes": MAX_EXPANDED_BYTES,
                   "per_file_bytes": MAX_FILE_BYTES, "stdout_bytes": MAX_STDOUT_BYTES},
    }
    exit_code = 1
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
        inspector.put("inspection-started.json", json_bytes(receipt))
        for signum in (signal.SIGALRM, signal.SIGTERM, signal.SIGINT):
            signal.signal(signum, interrupted)
        signal.setitimer(signal.ITIMER_REAL, DEADLINE_SECONDS)
        receipt["provider_binding"] = inspector.provider_bindings()
        zip_path = inspector.acquire_zip()
        inspector.inspect_zip(zip_path)
        # Preserve and frame all safe original bytes even when a later context guard differs.
        context_error = None
        try:
            receipt["original_context"] = inspector.original_context()
        except BaseException as error:
            context_error = error
            receipt["original_context_error_type"] = type(error).__name__
            if isinstance(error, InspectionFailure):
                receipt["original_context_error_code"] = str(error)
        inspector.frames()
        receipt["complete_original_file_frames"] = True
        if context_error is not None:
            raise context_error
        receipt["status"] = "INSPECTED_ORIGINAL_CLEANUP_FAILURE_ARTIFACT"
        receipt["complete_original_file_frames"] = True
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
            receipt["retained_original_files"] = inspector.files
            receipt["wire_bytes_observed"] = inspector.wire_bytes
            receipt["stdout_bytes_observed"] = inspector.stdout_bytes
            receipt["elapsed_seconds"] = round(time.monotonic() - inspector.start, 6)
            try:
                inspector.put("inspection-receipt.json", json_bytes(receipt))
            except BaseException as error:
                receipt["status_before_custody_failure"] = receipt["status"]
                receipt["status"] = "INSPECTION_CUSTODY_FAILED"
                exit_code = exit_code or 74
                print("P196_INSPECTION_CUSTODY_FAILURE " + type(error).__name__, flush=True)
        print("P196_INSPECTION_RESULT " + json.dumps({
            "status": receipt["status"], "exit_code": exit_code,
            "original_run_conclusion": "failure", "native_acceptance": "NOT_CLAIMED",
            "original_file_count_retained": len(inspector.files) if inspector else 0,
        }, sort_keys=True), flush=True)
        token = ""
    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
