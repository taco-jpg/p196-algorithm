#!/usr/bin/env python3
"""Inspect one pinned source-preparation failure artifact; never execute its contents."""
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
RUN = 51763542113
ATTEMPT = 1
JOB = 160024074325
CONTROL = "73bb31e6a2cff2baea24268b750ddc2d3ad6a471"
CONTROL_TREE = "ab1d5d118891120188b241d3f21f96af5e3ce4a3"
ORIGINAL_BRANCH = "maintenance/subject-migration-final-continuation-20261225"
INSPECTION_BRANCH = "maintenance/subject-migration-source-failure-inspection-20261225"
ARTIFACT = 17839787523
ARTIFACT_NAME = "p196-source-preparation-51763542113-1"
ZIP_BYTES = 82742
ZIP_SHA256 = "51c1254ea46f1127767f9beaccbd6c77c1ce42360fe814c7053a61e4ad7c47fe"
API = "https://api.github.com/repos/" + REPOSITORY
EVIDENCE_NAME = "source-failure-inspection-51763542113-1"
MAX_API_BYTES = 1024 * 1024
MAX_WIRE_BYTES = 6 * 1024 * 1024
MAX_FILE_BYTES = 1024 * 1024
MAX_EXPANDED_BYTES = 2 * 1024 * 1024
MAX_STDOUT_BYTES = 3 * 1024 * 1024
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
# Expected layout from the pinned original workflow/log; runtime ZIP validation is still required.
EXPECTED_FILES = {
    "bootstrap-receipt.json",
    "bootstrap-source-identities.json",
    "checkpoint/receipt.json",
    "component-launchers/capture-new-source-inputs.json",
    "component-launchers/capture-new-source-inputs.stderr",
    "component-launchers/capture-new-source-inputs.stdout",
    "component-launchers/emit-constant-only-builder-port.json",
    "component-launchers/emit-constant-only-builder-port.stderr",
    "component-launchers/emit-constant-only-builder-port.stdout",
    "component-launchers/prepare-report170-component.json",
    "component-launchers/prepare-report170-component.stderr",
    "component-launchers/prepare-report170-component.stdout",
    "component-launchers/prepare-three-document-clarification.json",
    "component-launchers/prepare-three-document-clarification.stderr",
    "component-launchers/prepare-three-document-clarification.stdout",
    "component-phases/capture-new-source-inputs.json",
    "component-phases/capture-new-source-inputs.log",
    "component-phases/emit-constant-only-builder-port.json",
    "component-phases/emit-constant-only-builder-port.log",
    "component-phases/prepare-report170-component.json",
    "component-phases/prepare-report170-component.log",
    "component-phases/prepare-three-document-clarification.json",
    "component-phases/prepare-three-document-clarification.log",
    "context.json",
    "current-history-phases/current-history-list-only.json",
    "current-history-phases/current-history-list-only.log",
    "phases/genuine-source-materialization.json",
    "phases/genuine-source-materialization.log",
    "phases/source-artifact-intake.json",
    "phases/source-artifact-intake.log",
    "workflow-outcomes.json",
}
EXPECTED_DIRECTORIES = {
    "checkpoint/", "component-launchers/", "component-phases/",
    "current-history-phases/", "phases/",
}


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
            ("event", "push"), ("name", "Prepare the exact mathematical source migration"),
            ("path", ".github/workflows/source-preparation.yml"), ("workflow_id", 467857149),
        ):
            same(run[key], value, "original-run-" + key)
        for key in ("repository", "head_repository"):
            same(run[key]["id"], REPOSITORY_ID, "original-repository-id")
            same(run[key]["full_name"], REPOSITORY, "original-repository-name")
        jobs = self.api_json("original-attempt-jobs",
                             "/actions/runs/%d/jobs?filter=latest&per_page=100" % RUN)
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
            ("Initialize the owned source preparation workspace", "success"),
            ("Check out the exact reviewed source controls", "success"),
            ("Verify and materialize the complete pinned controls", "success"),
            ("Bind the source intake to the actual controller", "success"),
            ("Acquire and verify the two original source artifacts", "success"),
            ("Bind the actual source materialization request", "success"),
            ("Materialize the exact recovered mathematical source tree", "success"),
            ("Record the actual current historical source requirements", "success"),
            ("Prepare the capture and reviewed source components", "success"),
            ("Retain the actual workspace and every completed preparation", "failure"),
            ("Preserve the actual workflow outcomes", "success"),
            ("Upload the original preparation checkpoint", "success"),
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
            ("created_at", "2026-12-25T09:34:07Z"),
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
            need(31 <= len(entries) <= 36, "zip-entry-count")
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
                    need(name in EXPECTED_DIRECTORIES and kind in (0, stat.S_IFDIR)
                         and item.file_size == 0 and item.CRC == 0, "zip-directory")
                    same(archive.read(item), b"", "zip-directory-body")
                    continue
                need(kind in (0, stat.S_IFREG), "zip-special-file")
                need(0 <= item.file_size <= MAX_FILE_BYTES and item.compress_size <= ZIP_BYTES,
                     "zip-file-size")
                expanded += item.file_size
                need(expanded <= MAX_EXPANDED_BYTES, "zip-expanded-limit")
                regular.append(item)
            same(len(regular), 31, "zip-regular-file-count")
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
            "schema": "p196.original-source-failure-artifact-members.v1",
            "artifact_id": ARTIFACT, "zip_bytes": ZIP_BYTES, "zip_sha256": ZIP_SHA256,
            "regular_files": self.files, "regular_file_count": 31,
            "expanded_bytes": expanded, "native_acceptance": "NOT_CLAIMED",
        }))

    def member(self, name):
        return (self.root / "original-files" / name).read_bytes()

    def original_context(self):
        context = object_json(self.member("context.json"))
        outcomes = object_json(self.member("workflow-outcomes.json"))
        same(context["schema"], "p196.source-preparation-workflow-context.v1", "original-context-schema")
        same(outcomes["schema"], "p196.source-preparation-workflow-outcomes.v1", "original-outcomes-schema")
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
        expected_steps = {
            name: "success" for name in (
                "INITIALIZE", "CHECKOUT", "BOOTSTRAP", "INTAKE_BINDING", "INTAKE",
                "MATERIALIZATION_BINDING", "MATERIALIZATION", "HISTORY_LIST", "COMPONENTS"
            )
        }
        expected_steps["WORKSPACE_EXPORT"] = "failure"
        same(outcomes["steps"], expected_steps, "original-source-step-outcomes")
        snapshots = outcomes["diagnostic_snapshots"]
        need(type(snapshots) is list and len(snapshots) == 4, "original-snapshot-count")
        expected_snapshots = {
            "phases": "phases",
            "source_preparation/phases": "component-phases",
            "source_preparation/launchers": "component-launchers",
            "current_history/phases": "current-history-phases",
        }
        seen_sources, seen_files = set(), set()
        for snapshot in snapshots:
            source = snapshot["source"]
            need(source in expected_snapshots and source not in seen_sources, "original-snapshot-source")
            seen_sources.add(source)
            same(snapshot["destination"], expected_snapshots[source], "original-snapshot-destination")
            same(snapshot["status"], "DIAGNOSTIC_PARTIAL_SNAPSHOT", "original-snapshot-status")
            same(snapshot["terminal_acceptance"], False, "original-snapshot-acceptance")
            need(type(snapshot["files"]) is list, "original-snapshot-files")
            for row in snapshot["files"]:
                name = row["path"]
                need(name in EXPECTED_FILES and name not in seen_files
                     and name.startswith(snapshot["destination"] + "/"), "original-snapshot-file")
                seen_files.add(name)
                raw = self.member(name)
                same(len(raw), row["bytes"], "original-snapshot-bytes")
                same(hashlib.sha256(raw).hexdigest(), row["sha256"], "original-snapshot-sha256")
        expected_diagnostics = EXPECTED_FILES - {
            "context.json", "bootstrap-source-identities.json", "bootstrap-receipt.json",
            "workflow-outcomes.json", "checkpoint/receipt.json",
        }
        same(seen_files, expected_diagnostics, "original-diagnostic-file-set")
        checkpoint_raw = self.member("checkpoint/receipt.json")
        checkpoint = object_json(checkpoint_raw)
        # Preserve the complete receipt/process lists in file frames; do not infer a cause.
        guards = checkpoint.get("process_guards")
        return {
            "original_workflow_steps": outcomes["steps"],
            "diagnostic_snapshot_files": len(seen_files),
            "checkpoint_receipt": identity(checkpoint_raw),
            "checkpoint_status_observed": checkpoint.get("status"),
            "checkpoint_process_guards_present": "process_guards" in checkpoint,
            "checkpoint_process_guard_count": len(guards) if type(guards) is list else None,
            "writer_gate_diagnosis": "NOT_INFERRED",
            "scope": "Exact original failed source-preparation custody only; copied diagnostic statuses do not grant workspace, canonical, or native acceptance.",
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
        transfers = [dict(item, role="original-member") for item in self.files]
        zip_raw = (self.root / "original-artifact.zip").read_bytes()
        same(len(zip_raw), ZIP_BYTES, "frame-original-zip-length")
        same(hashlib.sha256(zip_raw).hexdigest(), ZIP_SHA256, "frame-original-zip-sha256")
        zip_item = identity(zip_raw)
        zip_item.update(path="original-artifact.zip", role="original-zip-custody")
        transfers.append(zip_item)

        def transferred_bytes(item):
            if item["role"] == "original-zip-custody":
                return (self.root / "original-artifact.zip").read_bytes()
            return self.member(item["path"])

        # Check every complete body before any frame; never redact or reconstruct originals.
        for item in transfers:
            self.remaining()
            raw = transferred_bytes(item)
            same(identity(raw), {key: item[key] for key in ("bytes", "sha256", "git_blob")},
                 "frame-preimage")
            need(self.token.encode() not in raw and SECRET_TEXT.search(raw) is None,
                 "original-body-secret-output-blocked")
        transfer_manifest = self.put("original-transfer-manifest.json", json_bytes({
            "schema": "p196.source-failure-original-transfer-members.v1",
            "original_member_count": len(self.files), "original_zip_custody_files": 1,
            "files": transfers, "zip_reconstructed": False,
        }))
        self.emit("P196_ORIGINAL_FILES_BEGIN", {
            "schema": "p196.original-artifact-base64-frames.v1", "artifact_id": ARTIFACT,
            "run_id": RUN, "run_attempt": ATTEMPT, "job_id": JOB,
            "zip_sha256": ZIP_SHA256, "files": transfers,
            "original_member_count": len(self.files), "original_zip_custody_files": 1,
            "zip_reconstructed": False, "transfer_manifest": transfer_manifest,
            "native_acceptance": "NOT_CLAIMED", "original_run_conclusion": "failure",
        })
        for index, item in enumerate(transfers):
            raw = transferred_bytes(item)
            count = max(1, (len(raw) + FRAME_BYTES - 1) // FRAME_BYTES)
            for part in range(count):
                offset = part * FRAME_BYTES
                chunk = raw[offset:offset + FRAME_BYTES]
                self.emit("P196_ORIGINAL_FILE_FRAME", {
                    "file_index": index, "path": item["path"], "role": item["role"],
                    "part": part, "parts": count,
                    "offset_bytes": offset, "decoded_bytes": len(chunk),
                    "file_bytes": item["bytes"], "file_sha256": item["sha256"],
                    "chunk_sha256": hashlib.sha256(chunk).hexdigest(),
                    "base64": base64.b64encode(chunk).decode("ascii"),
                })
        self.emit("P196_ORIGINAL_FILES_END", {
            "artifact_id": ARTIFACT, "complete_files": len(transfers),
            "complete_original_members": len(self.files), "complete_original_zip_custody_files": 1,
            "complete_bytes": sum(item["bytes"] for item in transfers),
            "members_manifest": identity((self.root / "original-files-manifest.json").read_bytes()),
            "transfer_manifest": transfer_manifest, "zip_reconstructed": False,
            "original_run_conclusion": "failure", "native_acceptance": "NOT_CLAIMED",
        })


def interrupted(signum, _frame):
    raise InspectionFailure("inspection-deadline-or-signal-%d" % signum)


def main():
    token = os.environ.pop("GH_TOKEN", "")
    inspector = None
    root = None
    receipt = {
        "schema": "p196.original-source-preparation-failure-artifact-inspection.v1",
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
        # Frames preserve exact verified bytes even if the later context check fails.
        inspector.frames()
        receipt["complete_original_file_frames"] = True
        receipt["complete_original_zip_frames"] = True
        receipt["original_context"] = inspector.original_context()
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
