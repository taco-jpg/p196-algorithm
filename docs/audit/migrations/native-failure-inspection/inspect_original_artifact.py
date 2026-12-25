#!/usr/bin/env python3
"""Inspect one pinned failed native artifact; never execute its contents."""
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
RUN = 51707347346
ATTEMPT = 1
JOB = 159842882098
CONTROL = "c77d7a56b92eaf1f47e05308f72dcb49aff22016"
CONTROL_TREE = "cdc15f9d15fe1eae2fdadc3d8f5b0e348af7f20d"
ORIGINAL_BRANCH = "maintenance/subject-migration-runtime-20261224"
INSPECTION_BRANCH = "maintenance/subject-migration-native-failure-inspection-20261225"
CANDIDATE = "f1456b7c541ac609c61e2124121ae82f9aeb8712"
CANDIDATE_TREE = "442a418d6d6c27117a04800db6d00dfcf32f2279"
TRANSPORT_SHA256 = "45d2212608233d9f3727c1b23632dfcd28d06984c152f86dd668855fae8f3e18"
ARTIFACT = 17834845333
ARTIFACT_NAME = "physical-migration-native-51707347346-1"
ZIP_BYTES = 329453
ZIP_SHA256 = "ff3c67cf5eaaf7ed94327622ca4ff589913351622f558809f68edb035dbdf8d0"
API = "https://api.github.com/repos/" + REPOSITORY
EVIDENCE_NAME = "native-failure-inspection-51707347346-1"
PHASES = (
    "candidate-identity", "elan-install", "runtime-setup",
    "reproduction-regressions", "compiler-selector-check", "canonical-verification",
)
MAX_API_BYTES = 1024 * 1024
MAX_WIRE_BYTES = 6 * 1024 * 1024
MAX_FILE_BYTES = 24 * 1024 * 1024
MAX_EXPANDED_BYTES = 32 * 1024 * 1024
MAX_STDOUT_BYTES = 46 * 1024 * 1024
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
EXPECTED_FILES = {
    "job-started.json", "job-initialization.log", "job-outcomes.json",
    "job-outcomes.log", "native-verification.json", "runtime/runtime-preparation.json",
}
EXPECTED_FILES |= {name + suffix for name in PHASES for suffix in (".json", ".log")}
EXPECTED_FILES |= {"runtime/runtime-command-%03d.log" % i for i in range(1, 15)}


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
        headers = {"User-Agent": "p196-original-native-artifact-inspector",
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
            ("event", "push"), ("name", "Verify physical migration native inputs"),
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
            ("id", JOB), ("run_id", RUN), ("run_attempt", ATTEMPT), ("name", "native"),
            ("head_sha", CONTROL), ("head_branch", ORIGINAL_BRANCH),
            ("status", "completed"), ("conclusion", "failure"),
        ):
            same(job[key], value, "original-job-" + key)
        steps = job["steps"]
        need(type(steps) is list and len({step["name"] for step in steps}) == len(steps),
             "original-job-step-names")
        for name, expected in (
            ("Run the full canonical compilation, kernel replay and axiom gate", "failure"),
            ("Save candidate-bound progress after success or failure", "success"),
            ("Preserve all phase receipts and raw logs", "success"),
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
            ("created_at", "2026-12-25T07:42:38Z"),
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
            need(32 <= len(entries) <= 33, "zip-entry-count")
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
                    need(name == "runtime/" and kind in (0, stat.S_IFDIR)
                         and item.file_size == 0 and item.CRC == 0, "zip-directory")
                    same(archive.read(item), b"", "zip-directory-body")
                    continue
                need(kind in (0, stat.S_IFREG), "zip-special-file")
                need(0 <= item.file_size <= MAX_FILE_BYTES and item.compress_size <= ZIP_BYTES,
                     "zip-file-size")
                expanded += item.file_size
                need(expanded <= MAX_EXPANDED_BYTES, "zip-expanded-limit")
                regular.append(item)
            same(len(regular), 32, "zip-regular-file-count")
            same({item.filename for item in regular}, EXPECTED_FILES, "zip-producer-layout")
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
            "schema": "p196.original-native-artifact-members.v1",
            "artifact_id": ARTIFACT, "zip_bytes": ZIP_BYTES, "zip_sha256": ZIP_SHA256,
            "regular_files": self.files, "regular_file_count": 32,
            "expanded_bytes": expanded, "native_acceptance": "NOT_CLAIMED",
        }))

    def member(self, name):
        return (self.root / "original-files" / name).read_bytes()

    def original_context(self):
        started = object_json(self.member("job-started.json"))
        outcomes = object_json(self.member("job-outcomes.json"))
        for value, status in ((started, "started-before-checkout"),
                              (outcomes, "step-outcomes-recorded")):
            for key, expected in (
                ("schema_version", 1), ("status", status), ("job", "native"),
                ("control_commit", CONTROL), ("candidate_commit", CANDIDATE),
                ("candidate_tree", CANDIDATE_TREE), ("manifest_sha256", TRANSPORT_SHA256),
                ("main_updated", False),
            ):
                same(value[key], expected, "original-member-" + key)
        same(started["run_id"], str(RUN), "original-start-run")
        same(started["run_attempt"], str(ATTEMPT), "original-start-attempt")
        same(object_json(self.member("job-initialization.log")), started, "original-initialization-log")
        same(object_json(self.member("job-outcomes.log")), outcomes, "original-outcomes-log")
        same(outcomes["steps"]["canonical_gate"],
             {"outcome": "failure", "conclusion": "failure"}, "original-canonical-failure")
        for name in ("candidate_identity", "cache_save", "runtime_prepare", "reproduction_tests"):
            same(outcomes["steps"][name], {"outcome": "success", "conclusion": "success"},
                 "original-outcome-" + name)
        observations = {}
        for name in PHASES:
            phase = object_json(self.member(name + ".json"))
            same(phase["phase"], name, "original-phase-name")
            for key, expected in (
                ("GITHUB_REPOSITORY", REPOSITORY), ("GITHUB_SHA", CONTROL),
                ("GITHUB_RUN_ID", str(RUN)), ("GITHUB_RUN_ATTEMPT", str(ATTEMPT)),
                ("GITHUB_JOB", "native"), ("P196_CANDIDATE_COMMIT", CANDIDATE),
                ("P196_CANDIDATE_TREE", CANDIDATE_TREE),
            ):
                same(phase["run"][key], expected, "original-phase-context-" + key)
            same(phase["source"]["commit"], CANDIDATE, "original-phase-source")
            same(phase["source"]["tree"], CANDIDATE_TREE, "original-phase-tree")
            observations[name] = {key: phase.get(key) for key in (
                "status", "returncode", "runner_exit_code", "interruption_signal",
                "timeout_seconds", "started_at", "finished_at", "log"
            )}
        # These are original statuses, not a new validation of the report's mathematics.
        report = object_json(self.member("native-verification.json"))
        runtime = object_json(self.member("runtime/runtime-preparation.json"))
        return {
            "candidate_commit": CANDIDATE, "candidate_tree": CANDIDATE_TREE,
            "phase_observations": observations,
            "native_report_status_observed": report.get("status"),
            "runtime_status_observed": runtime.get("status"),
            "replay_cache_action_observed": runtime.get("replay_cache", {}).get("action"),
            "original_canonical_gate_outcome": outcomes["steps"]["canonical_gate"],
            "scope": "Original file identities and context only; no compilation, replay, or proof review.",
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
        "schema": "p196.original-native-failure-artifact-inspection.v1",
        "status": "STARTED", "started_at": now(), "original_run_id": RUN,
        "original_attempt": ATTEMPT, "original_job_id": JOB,
        "original_conclusion": "failure", "artifact_id": ARTIFACT,
        "native_executed": False, "cache_modified": False, "main_updated": False,
        "source_mutated": False, "proof_acceptance": "NOT_CLAIMED",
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
        # Preserve all original bytes before checking receipt context.
        receipt["original_context"] = inspector.original_context()
        inspector.frames()
        receipt["status"] = "INSPECTED_ORIGINAL_FAILURE_ARTIFACT"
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
